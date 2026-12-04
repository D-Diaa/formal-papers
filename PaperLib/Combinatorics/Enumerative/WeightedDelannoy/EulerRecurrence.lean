module

public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
public import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Euler Differential Operators, Recurrence Extraction, and Rational Partial Fractions

First- and second-order Euler differential operators on formal power series `R⟦X⟧`, exact
polynomial-coefficient recurrence extraction from inhomogeneous Euler ODEs, uniqueness for regular
P-recurrences, a direct bridge to `TauCeti`'s canonical `PowerSeries.IsDFinite`, and algebraic
partial-fraction and simple-pole residue helpers over a field.

## Main definitions

* `PaperLib.PowerSeries.eulerFirstOrderOp`, `PaperLib.PowerSeries.eulerSecondOrderOp`: first- and
  second-order Euler differential operators on `R⟦X⟧`.
* `PaperLib.PowerSeries.eulerSecondOrderRecPoly`,
  `PaperLib.PowerSeries.eulerSecondOrderShiftRecPoly`: polynomial coefficients of the recurrence
  extracted from a second-order Euler differential operator.
* `PaperLib.PowerSeries.simplePoleResidue`: algebraic simple-pole residue `P(r) / Q(r)` of a
  rational expression `P(x) / ((x - r) * Q(x))` over a field.

## Main results

* `PaperLib.PowerSeries.coeff_X_mul_derivative`,
  `PaperLib.PowerSeries.coeff_X_sq_mul_derivative_two`: coefficient extraction for `X * f'` and
  `X ^ 2 * f''`.
* `PaperLib.PowerSeries.natDegree_eulerSecondOrderRecPoly_le_two`,
  `PaperLib.PowerSeries.natDegree_eulerSecondOrderRecPoly_le_one_of_eq_zero`,
  `PaperLib.PowerSeries.coeff_eulerSecondOrderOp_eq_sum`,
  `PaperLib.PowerSeries.coeff_add_eulerSecondOrderOp_eq_sum`,
  `PaperLib.PowerSeries.eulerSecondOrderOp_eq_coe_iff`: degree bounds, coefficient-recurrence
  extraction, and exact `iff` characterization for inhomogeneous second-order Euler ODEs.
* `PaperLib.PowerSeries.eq_of_pRecurrence_of_eval_ne_zero_ge`,
  `PaperLib.PowerSeries.eq_of_pRecurrence_of_eval_ne_zero`: uniqueness for regular P-recurrences
  over an integral domain.
* `PaperLib.PowerSeries.isDFinite_of_sum_smul_iterate_derivative_eq_coe`,
  `PaperLib.PowerSeries.isDFinite_of_eulerFirstOrderOp_eq_coe`,
  `PaperLib.PowerSeries.isDFinite_of_eulerSecondOrderOp_eq_coe`,
  `PaperLib.PowerSeries.exists_pRecursive_of_eulerFirstOrderOp_eq_coe`,
  `PaperLib.PowerSeries.exists_pRecursive_of_eulerSecondOrderOp_eq_coe`: bridge to
  `PowerSeries.IsDFinite` and P-recursiveness.
* `PaperLib.PowerSeries.partialFraction_two_linear_factors`,
  `PaperLib.PowerSeries.partialFraction_two_affine_factors`,
  `PaperLib.PowerSeries.simplePoleResidue_eval`,
  `PaperLib.PowerSeries.partialFraction_poly_two_linear_factors`,
  `PaperLib.PowerSeries.partialFraction_prod_linear_factors`: partial-fraction and simple-pole
  residue identities.
* `PaperLib.PowerSeries.eulerFirstOrderOp_mk_two_pow`,
  `PaperLib.PowerSeries.eulerSecondOrderOp_mk_two_pow`,
  `PaperLib.PowerSeries.isDFinite_mk_two_pow`,
  `PaperLib.PowerSeries.not_isDFinite_lacunary_two_pow`,
  `PaperLib.PowerSeries.exists_eulerSecondOrderOp_zero_and_not_isDFinite`: positive and
  hypothesis-sharpness witnesses.

## References

* G. E. Andrews, *On the Foundations of Combinatorial Theory V, Eulerian Differential Operators*,
  Studies in Applied Mathematics (1971), DOI: `10.1002/sapm1971504345`.
* L. Lipshitz, *D-finite power series*, Journal of Algebra (1989),
  DOI: `10.1016/0021-8693(89)90222-6`.
* R. P. Stanley, *Differentiably Finite Power Series*, European Journal of Combinatorics (1980),
  DOI: `10.1016/s0195-6698(80)80051-5`.
* R. P. Stanley and S. Fomin, *Enumerative Combinatorics*, Cambridge University Press (1999),
  DOI: `10.1017/cbo9780511609589`.
* H. S. Wilf, *generatingfunctionology*, Academic Press (1994),
  DOI: `10.1016/c2009-0-02369-1`.
-/

public section

open scoped Polynomial
open _root_.PowerSeries

namespace PaperLib.PowerSeries

/-! ### Euler differential operators -/

section EulerOperatorsSemiring

variable {R : Type*} [CommSemiring R]

/-- First-order Euler differential operator `f ↦ q₀ f + q₁ (X f')` on `R⟦X⟧`. -/
noncomputable def eulerFirstOrderOp (q₀ q₁ : R[X]) (f : R⟦X⟧) : R⟦X⟧ :=
  (q₀ : R⟦X⟧) * f + (q₁ : R⟦X⟧) * (X * d⁄dX f)

/-- Second-order Euler differential operator `f ↦ q₀ f + q₁ (X f') + q₂ (X² f'')` on `R⟦X⟧`. -/
noncomputable def eulerSecondOrderOp (q₀ q₁ q₂ : R[X]) (f : R⟦X⟧) : R⟦X⟧ :=
  (q₀ : R⟦X⟧) * f + (q₁ : R⟦X⟧) * (X * d⁄dX f) + (q₂ : R⟦X⟧) * (X ^ 2 * (d⁄dX)^[2] f)

theorem eulerFirstOrderOp_def (q₀ q₁ : R[X]) (f : R⟦X⟧) :
    eulerFirstOrderOp q₀ q₁ f = (q₀ : R⟦X⟧) * f + (q₁ : R⟦X⟧) * (X * d⁄dX f) := by rfl

theorem eulerSecondOrderOp_def (q₀ q₁ q₂ : R[X]) (f : R⟦X⟧) :
    eulerSecondOrderOp q₀ q₁ q₂ f =
      (q₀ : R⟦X⟧) * f + (q₁ : R⟦X⟧) * (X * d⁄dX f) +
        (q₂ : R⟦X⟧) * (X ^ 2 * (d⁄dX)^[2] f) := by rfl

@[simp] theorem eulerSecondOrderOp_zero_q2 (q₀ q₁ : R[X]) (f : R⟦X⟧) :
    eulerSecondOrderOp q₀ q₁ 0 f = eulerFirstOrderOp q₀ q₁ f := by
  simp [eulerSecondOrderOp_def, eulerFirstOrderOp_def]

@[simp] theorem eulerFirstOrderOp_zero_q1 (q₀ : R[X]) (f : R⟦X⟧) :
    eulerFirstOrderOp q₀ 0 f = (q₀ : R⟦X⟧) * f := by simp [eulerFirstOrderOp_def]

@[simp] theorem eulerFirstOrderOp_zero_right (q₀ q₁ : R[X]) :
    eulerFirstOrderOp q₀ q₁ 0 = 0 := by simp [eulerFirstOrderOp_def]

@[simp] theorem eulerSecondOrderOp_zero_right (q₀ q₁ q₂ : R[X]) :
    eulerSecondOrderOp q₀ q₁ q₂ 0 = 0 := by simp [eulerSecondOrderOp_def]

theorem eulerFirstOrderOp_zero_left (f : R⟦X⟧) : eulerFirstOrderOp 0 0 f = 0 := by simp

theorem eulerSecondOrderOp_zero_left (f : R⟦X⟧) : eulerSecondOrderOp 0 0 0 f = 0 := by simp

theorem eulerFirstOrderOp_add (q₀ q₁ : R[X]) (f g : R⟦X⟧) :
    eulerFirstOrderOp q₀ q₁ (f + g) = eulerFirstOrderOp q₀ q₁ f + eulerFirstOrderOp q₀ q₁ g := by
  simp only [eulerFirstOrderOp_def, map_add]; ring

theorem eulerSecondOrderOp_add (q₀ q₁ q₂ : R[X]) (f g : R⟦X⟧) :
    eulerSecondOrderOp q₀ q₁ q₂ (f + g) =
      eulerSecondOrderOp q₀ q₁ q₂ f + eulerSecondOrderOp q₀ q₁ q₂ g := by
  simp only [eulerSecondOrderOp_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
    map_add]; ring

theorem eulerFirstOrderOp_smul (q₀ q₁ : R[X]) (r : R) (f : R⟦X⟧) :
    eulerFirstOrderOp q₀ q₁ (r • f) = r • eulerFirstOrderOp q₀ q₁ f := by
  simp only [eulerFirstOrderOp_def, (d⁄dX).map_smul, smul_add, mul_smul_comm]

theorem eulerSecondOrderOp_smul (q₀ q₁ q₂ : R[X]) (r : R) (f : R⟦X⟧) :
    eulerSecondOrderOp q₀ q₁ q₂ (r • f) = r • eulerSecondOrderOp q₀ q₁ q₂ f := by
  simp only [eulerSecondOrderOp_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
    (d⁄dX).map_smul, smul_add, mul_smul_comm]

private theorem poly_smul_eq_coe_mul (p : R[X]) (g : R⟦X⟧) : p • g = (p : R⟦X⟧) * g := by
  rw [Algebra.smul_def, algebraMap_apply']; simp

/-- Rewrite a first-order Euler operator using the `R[X]`-module action on `R⟦X⟧`. -/
theorem eulerFirstOrderOp_eq_smul (q₀ q₁ : R[X]) (f : R⟦X⟧) :
    eulerFirstOrderOp q₀ q₁ f = q₀ • f + (Polynomial.X * q₁) • d⁄dX f := by
  simp only [eulerFirstOrderOp_def, poly_smul_eq_coe_mul, Polynomial.coe_mul, Polynomial.coe_X]
  ring

/-- Rewrite a second-order Euler operator using the `R[X]`-module action on `R⟦X⟧`. -/
theorem eulerSecondOrderOp_eq_smul (q₀ q₁ q₂ : R[X]) (f : R⟦X⟧) :
    eulerSecondOrderOp q₀ q₁ q₂ f =
      q₀ • f + (Polynomial.X * q₁) • d⁄dX f + (Polynomial.X ^ 2 * q₂) • (d⁄dX)^[2] f := by
  simp only [eulerSecondOrderOp_def, poly_smul_eq_coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X]; ring

/-- The `m`-th coefficient of `X * f'` is `m * coeff m f`. -/
@[simp] theorem coeff_X_mul_derivative (f : R⟦X⟧) (m : ℕ) :
    coeff m (X * d⁄dX f) = (m : R) * coeff m f := by
  simpa using coeff_X_pow_mul_iterate_derivative f 1 m

end EulerOperatorsSemiring

section EulerOperatorsRing

variable {R : Type*} [CommRing R]

theorem eulerFirstOrderOp_neg (q₀ q₁ : R[X]) (f : R⟦X⟧) :
    eulerFirstOrderOp q₀ q₁ (-f) = -eulerFirstOrderOp q₀ q₁ f := by
  simp only [eulerFirstOrderOp_def, map_neg]; ring

theorem eulerFirstOrderOp_sub (q₀ q₁ : R[X]) (f g : R⟦X⟧) :
    eulerFirstOrderOp q₀ q₁ (f - g) = eulerFirstOrderOp q₀ q₁ f - eulerFirstOrderOp q₀ q₁ g := by
  rw [sub_eq_add_neg, eulerFirstOrderOp_add, eulerFirstOrderOp_neg, sub_eq_add_neg]

theorem eulerSecondOrderOp_neg (q₀ q₁ q₂ : R[X]) (f : R⟦X⟧) :
    eulerSecondOrderOp q₀ q₁ q₂ (-f) = -eulerSecondOrderOp q₀ q₁ q₂ f := by
  simp only [eulerSecondOrderOp_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
    map_neg]; ring

theorem eulerSecondOrderOp_sub (q₀ q₁ q₂ : R[X]) (f g : R⟦X⟧) :
    eulerSecondOrderOp q₀ q₁ q₂ (f - g) =
      eulerSecondOrderOp q₀ q₁ q₂ f - eulerSecondOrderOp q₀ q₁ q₂ g := by
  rw [sub_eq_add_neg, eulerSecondOrderOp_add, eulerSecondOrderOp_neg, sub_eq_add_neg]

/-- The `m`-th coefficient of `X ^ 2 * f''` is `m * (m - 1) * coeff m f`. -/
theorem coeff_X_sq_mul_derivative_two (f : R⟦X⟧) (m : ℕ) :
    coeff m (X ^ 2 * (d⁄dX)^[2] f) = (m : R) * ((m : R) - 1) * coeff m f := by
  rw [coeff_X_pow_mul_iterate_derivative f 2 m]; congr 1
  cases m with
  | zero => simp
  | succ k => rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring

/-! ### Exact polynomial-coefficient recurrence extraction -/

/-- The `j`-th polynomial coefficient in the recurrence extracted from
`q₀ f + q₁ (X f') + q₂ (X² f'')`. At `m : R`, it evaluates to
`q₀.coeff j + q₁.coeff j * (m - j) + q₂.coeff j * (m - j) * (m - j - 1)`. -/
noncomputable def eulerSecondOrderRecPoly (q₀ q₁ q₂ : R[X]) (j : ℕ) : R[X] :=
  Polynomial.C (q₀.coeff j) +
    Polynomial.C (q₁.coeff j) * (Polynomial.X - Polynomial.C (j : R)) +
    Polynomial.C (q₂.coeff j) * (Polynomial.X - Polynomial.C (j : R)) *
      (Polynomial.X - Polynomial.C (j : R) - 1)

theorem eulerSecondOrderRecPoly_def (q₀ q₁ q₂ : R[X]) (j : ℕ) :
    eulerSecondOrderRecPoly q₀ q₁ q₂ j =
      Polynomial.C (q₀.coeff j) +
        Polynomial.C (q₁.coeff j) * (Polynomial.X - Polynomial.C (j : R)) +
        Polynomial.C (q₂.coeff j) * (Polynomial.X - Polynomial.C (j : R)) *
          (Polynomial.X - Polynomial.C (j : R) - 1) := by rfl

@[simp] theorem eval_eulerSecondOrderRecPoly (q₀ q₁ q₂ : R[X]) (j : ℕ) (x : R) :
    (eulerSecondOrderRecPoly q₀ q₁ q₂ j).eval x =
      q₀.coeff j + q₁.coeff j * (x - (j : R)) +
        q₂.coeff j * (x - (j : R)) * (x - (j : R) - 1) := by
  simp [eulerSecondOrderRecPoly_def]

@[simp] theorem eulerSecondOrderRecPoly_zero_q2 (q₀ q₁ : R[X]) (j : ℕ) :
    eulerSecondOrderRecPoly q₀ q₁ 0 j =
      Polynomial.C (q₀.coeff j) +
        Polynomial.C (q₁.coeff j) * (Polynomial.X - Polynomial.C (j : R)) := by
  simp [eulerSecondOrderRecPoly_def]

/-- The shifted polynomial recurrence coefficient at index `n`, given by evaluating
`eulerSecondOrderRecPoly q₀ q₁ q₂ j` at `X + d`. -/
noncomputable def eulerSecondOrderShiftRecPoly (q₀ q₁ q₂ : R[X]) (d j : ℕ) : R[X] :=
  (eulerSecondOrderRecPoly q₀ q₁ q₂ j).comp (Polynomial.X + Polynomial.C (d : R))

theorem eulerSecondOrderShiftRecPoly_def (q₀ q₁ q₂ : R[X]) (d j : ℕ) :
    eulerSecondOrderShiftRecPoly q₀ q₁ q₂ d j =
      (eulerSecondOrderRecPoly q₀ q₁ q₂ j).comp (Polynomial.X + Polynomial.C (d : R)) := by rfl

@[simp] theorem eval_eulerSecondOrderShiftRecPoly (q₀ q₁ q₂ : R[X]) (d j : ℕ) (x : R) :
    (eulerSecondOrderShiftRecPoly q₀ q₁ q₂ d j).eval x =
      (eulerSecondOrderRecPoly q₀ q₁ q₂ j).eval (x + (d : R)) := by
  simp [eulerSecondOrderShiftRecPoly_def]

private theorem natDegree_X_sub_C_le (c : R) : (Polynomial.X - Polynomial.C c).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))

private theorem natDegree_comp_X_add_C_le (P : R[X]) (c : R) :
    (P.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ P.natDegree := by
  have hlin : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
  exact (Polynomial.natDegree_comp_le (p := P)).trans (by nlinarith)

/-- Every recurrence polynomial extracted from a second-order Euler operator has degree at
most `2`. -/
theorem natDegree_eulerSecondOrderRecPoly_le_two (q₀ q₁ q₂ : R[X]) (j : ℕ) :
    (eulerSecondOrderRecPoly q₀ q₁ q₂ j).natDegree ≤ 2 := by
  rw [eulerSecondOrderRecPoly_def]
  have hXsub := natDegree_X_sub_C_le (j : R)
  have hXsub1 : (Polynomial.X - Polynomial.C (j : R) - 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hXsub (by simp))
  have h1 := (Polynomial.natDegree_C_mul_le (q₁.coeff j) _).trans (hXsub.trans (by decide : 1 ≤ 2))
  have h2a := (Polynomial.natDegree_C_mul_le (q₂.coeff j) _).trans hXsub
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) h1))
      (Polynomial.natDegree_mul_le.trans (by omega)))

/-- When `q₂.coeff j = 0`, the `j`-th recurrence polynomial has degree at most `1`. -/
theorem natDegree_eulerSecondOrderRecPoly_le_one_of_coeff_eq_zero {q₀ q₁ q₂ : R[X]} {j : ℕ}
    (hq₂ : q₂.coeff j = 0) : (eulerSecondOrderRecPoly q₀ q₁ q₂ j).natDegree ≤ 1 := by
  rw [eulerSecondOrderRecPoly_def, hq₂, map_zero, zero_mul, zero_mul, add_zero]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)))

/-- When `q₂ = 0` (a first-order Euler operator), every extracted recurrence polynomial has degree
at most `1`. -/
theorem natDegree_eulerSecondOrderRecPoly_le_one_of_eq_zero {q₀ q₁ q₂ : R[X]} (hq₂ : q₂ = 0)
    (j : ℕ) : (eulerSecondOrderRecPoly q₀ q₁ q₂ j).natDegree ≤ 1 :=
  natDegree_eulerSecondOrderRecPoly_le_one_of_coeff_eq_zero (by simp [hq₂])

/-- Every shifted recurrence polynomial extracted from a second-order Euler operator has degree
at most `2`. -/
theorem natDegree_eulerSecondOrderShiftRecPoly_le_two (q₀ q₁ q₂ : R[X]) (d j : ℕ) :
    (eulerSecondOrderShiftRecPoly q₀ q₁ q₂ d j).natDegree ≤ 2 :=
  (natDegree_comp_X_add_C_le _ _).trans (natDegree_eulerSecondOrderRecPoly_le_two q₀ q₁ q₂ j)

/-- When `q₂ = 0`, every shifted recurrence polynomial has degree at most `1`. -/
theorem natDegree_eulerSecondOrderShiftRecPoly_le_one_of_eq_zero {q₀ q₁ q₂ : R[X]}
    (hq₂ : q₂ = 0) (d j : ℕ) : (eulerSecondOrderShiftRecPoly q₀ q₁ q₂ d j).natDegree ≤ 1 :=
  (natDegree_comp_X_add_C_le _ _).trans
    (natDegree_eulerSecondOrderRecPoly_le_one_of_eq_zero (q₀ := q₀) (q₁ := q₁) hq₂ j)

private theorem coeff_poly_mul_eq_sum {q : R[X]} {d m : ℕ} (hq : q.natDegree ≤ d) (hm : d ≤ m)
    (g : R⟦X⟧) :
    coeff m ((q : R⟦X⟧) * g) = ∑ j ∈ Finset.range (d + 1), q.coeff j * coeff (m - j) g := by
  rw [← poly_smul_eq_coe_mul]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)]
  rw [Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hm
  rw [mul_smul, polynomial_C_smul, polynomial_X_pow_smul, coeff_smul, smul_eq_mul, coeff_X_pow_mul']
  simp [hjm]

/-- Exact coefficient extraction for a second-order Euler differential operator: if
`q₀, q₁, q₂` have degree at most `d`, then for every `m ≥ d`,
`coeff m (eulerSecondOrderOp q₀ q₁ q₂ f)` equals
`∑ j ∈ range (d + 1), (eulerSecondOrderRecPoly q₀ q₁ q₂ j).eval m * coeff (m - j) f`. -/
theorem coeff_eulerSecondOrderOp_eq_sum {q₀ q₁ q₂ : R[X]} {d m : ℕ}
    (hq₀ : q₀.natDegree ≤ d) (hq₁ : q₁.natDegree ≤ d) (hq₂ : q₂.natDegree ≤ d)
    (hm : d ≤ m) (f : R⟦X⟧) :
    coeff m (eulerSecondOrderOp q₀ q₁ q₂ f) =
      ∑ j ∈ Finset.range (d + 1),
        (eulerSecondOrderRecPoly q₀ q₁ q₂ j).eval (m : R) * coeff (m - j) f := by
  rw [eulerSecondOrderOp_def, map_add, map_add, coeff_poly_mul_eq_sum hq₀ hm,
    coeff_poly_mul_eq_sum hq₁ hm, coeff_poly_mul_eq_sum hq₂ hm, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hm
  rw [coeff_X_mul_derivative, coeff_X_sq_mul_derivative_two, eval_eulerSecondOrderRecPoly,
    Nat.cast_sub hjm]; ring

/-- Shifted coefficient extraction for a second-order Euler differential operator at `n + d`. -/
theorem coeff_add_eulerSecondOrderOp_eq_sum {q₀ q₁ q₂ : R[X]} {d : ℕ}
    (hq₀ : q₀.natDegree ≤ d) (hq₁ : q₁.natDegree ≤ d) (hq₂ : q₂.natDegree ≤ d)
    (f : R⟦X⟧) (n : ℕ) :
    coeff (n + d) (eulerSecondOrderOp q₀ q₁ q₂ f) =
      ∑ j ∈ Finset.range (d + 1),
        (eulerSecondOrderShiftRecPoly q₀ q₁ q₂ d j).eval (n : R) * coeff (n + d - j) f := by
  rw [coeff_eulerSecondOrderOp_eq_sum hq₀ hq₁ hq₂ (Nat.le_add_left d n)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_eulerSecondOrderShiftRecPoly, Nat.cast_add]

/-- Exact characterization of an inhomogeneous second-order Euler ODE
`eulerSecondOrderOp q₀ q₁ q₂ f = (c : R⟦X⟧)` by its low-degree coefficient equations (`m < d`)
and the polynomial-coefficient recurrence for all `m ≥ d`. -/
theorem eulerSecondOrderOp_eq_coe_iff {q₀ q₁ q₂ c : R[X]} {d : ℕ}
    (hq₀ : q₀.natDegree ≤ d) (hq₁ : q₁.natDegree ≤ d) (hq₂ : q₂.natDegree ≤ d) (f : R⟦X⟧) :
    eulerSecondOrderOp q₀ q₁ q₂ f = (c : R⟦X⟧) ↔
      (∀ m < d, coeff m (eulerSecondOrderOp q₀ q₁ q₂ f) = c.coeff m) ∧
      (∀ m ≥ d, ∑ j ∈ Finset.range (d + 1),
        (eulerSecondOrderRecPoly q₀ q₁ q₂ j).eval (m : R) * coeff (m - j) f = c.coeff m) := by
  refine ⟨fun h ↦ ⟨fun m _ ↦ by rw [h, Polynomial.coeff_coe], fun m hm ↦ by
    rw [← coeff_eulerSecondOrderOp_eq_sum hq₀ hq₁ hq₂ hm, h, Polynomial.coeff_coe]⟩, ?_⟩
  rintro ⟨hlow, hhigh⟩; ext m; rw [Polynomial.coeff_coe]
  by_cases hm : m < d
  · exact hlow m hm
  · have hdm : d ≤ m := Nat.le_of_not_lt hm
    rw [coeff_eulerSecondOrderOp_eq_sum hq₀ hq₁ hq₂ hdm]; exact hhigh m hdm

/-- If `f` satisfies `eulerSecondOrderOp q₀ q₁ q₂ f = (c : R⟦X⟧)` with `q₀, q₁, q₂` of degree at
most `d`, then the extracted recurrence vanishes whenever `d ≤ m` and `c.coeff m = 0`. -/
theorem sum_eval_eulerSecondOrderRecPoly_eq_zero_of_eulerSecondOrderOp_eq_coe
    {q₀ q₁ q₂ c : R[X]} {d m : ℕ}
    (hq₀ : q₀.natDegree ≤ d) (hq₁ : q₁.natDegree ≤ d) (hq₂ : q₂.natDegree ≤ d)
    {f : R⟦X⟧} (hf : eulerSecondOrderOp q₀ q₁ q₂ f = (c : R⟦X⟧))
    (hdm : d ≤ m) (hcm : c.coeff m = 0) :
    ∑ j ∈ Finset.range (d + 1),
      (eulerSecondOrderRecPoly q₀ q₁ q₂ j).eval (m : R) * coeff (m - j) f = 0 := by
  rw [(eulerSecondOrderOp_eq_coe_iff hq₀ hq₁ hq₂ f).mp hf |>.2 m hdm, hcm]

/-- Corollary of `sum_eval_eulerSecondOrderRecPoly_eq_zero_of_eulerSecondOrderOp_eq_coe` for
every index `m` strictly exceeding `c.natDegree`. -/
theorem sum_eval_eulerSecondOrderRecPoly_eq_zero_of_natDegree_lt
    {q₀ q₁ q₂ c : R[X]} {d m : ℕ}
    (hq₀ : q₀.natDegree ≤ d) (hq₁ : q₁.natDegree ≤ d) (hq₂ : q₂.natDegree ≤ d)
    {f : R⟦X⟧} (hf : eulerSecondOrderOp q₀ q₁ q₂ f = (c : R⟦X⟧))
    (hdm : d ≤ m) (hcm : c.natDegree < m) :
    ∑ j ∈ Finset.range (d + 1),
      (eulerSecondOrderRecPoly q₀ q₁ q₂ j).eval (m : R) * coeff (m - j) f = 0 :=
  sum_eval_eulerSecondOrderRecPoly_eq_zero_of_eulerSecondOrderOp_eq_coe hq₀ hq₁ hq₂ hf hdm
    (Polynomial.coeff_eq_zero_of_natDegree_lt hcm)

/-! ### Uniqueness of solutions to regular P-recurrences -/

/-- **Uniqueness for P-recurrences above a threshold.** Over an integral domain `R`, if two
sequences `a, b : ℕ → R` agree on `m < M` (with `d ≤ M`) and both satisfy
`∑ j ∈ range (d + 1), (P j).eval m * a (m - j) = 0` for all `m ≥ M` with `(P 0).eval m ≠ 0`,
then `a = b`. -/
theorem eq_of_pRecurrence_of_eval_ne_zero_ge [IsDomain R] {d M : ℕ} (hdM : d ≤ M)
    {P : ℕ → R[X]} {a b : ℕ → R}
    (hinit : ∀ m < M, a m = b m)
    (ha : ∀ m ≥ M, ∑ j ∈ Finset.range (d + 1), (P j).eval (m : R) * a (m - j) = 0)
    (hb : ∀ m ≥ M, ∑ j ∈ Finset.range (d + 1), (P j).eval (m : R) * b (m - j) = 0)
    (hreg : ∀ m ≥ M, (P 0).eval (m : R) ≠ 0) : ∀ m, a m = b m := fun m ↦ by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < M
    · exact hinit m hm
    · have hMm : M ≤ m := Nat.le_of_not_lt hm
      have hdiff : ∑ j ∈ Finset.range (d + 1),
          (P j).eval (m : R) * (a (m - j) - b (m - j)) = 0 := by
        simpa [Finset.sum_sub_distrib, mul_sub] using congrArg₂ (· - ·) (ha m hMm) (hb m hMm)
      rw [Finset.sum_range_succ'] at hdiff
      have htail : ∑ j ∈ Finset.range d,
          (P (j + 1)).eval (m : R) * (a (m - (j + 1)) - b (m - (j + 1))) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_range.mp hj
          rw [ih _ (by omega : m - (j + 1) < m), sub_self, mul_zero]
      rw [htail, zero_add, Nat.sub_zero] at hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (hreg m hMm))

/-- **Uniqueness for shifted P-recurrences.** Over an integral domain `R`, if two sequences
`a, b : ℕ → R` agree on `m < d` and satisfy
`∑ j ∈ range (d + 1), (P j).eval n * a (n + d - j) = 0` for all `n : ℕ` with `(P 0).eval n ≠ 0`,
then `a = b`. -/
theorem eq_of_pRecurrence_of_eval_ne_zero [IsDomain R] {d : ℕ} {P : ℕ → R[X]} {a b : ℕ → R}
    (hinit : ∀ m < d, a m = b m)
    (ha : ∀ n : ℕ, ∑ j ∈ Finset.range (d + 1), (P j).eval (n : R) * a (n + d - j) = 0)
    (hb : ∀ n : ℕ, ∑ j ∈ Finset.range (d + 1), (P j).eval (n : R) * b (n + d - j) = 0)
    (hreg : ∀ n : ℕ, (P 0).eval (n : R) ≠ 0) : ∀ m, a m = b m := by
  let Q : ℕ → R[X] := fun j ↦ (P j).comp (Polynomial.X - Polynomial.C (d : R))
  have hQeval : ∀ (j m : ℕ), d ≤ m → (Q j).eval (m : R) = (P j).eval ((m - d : ℕ) : R) :=
    fun j m hdm ↦ by simp [Q, Nat.cast_sub hdm]
  have hshift : ∀ (c : ℕ → R),
      (∀ n : ℕ, ∑ j ∈ Finset.range (d + 1), (P j).eval (n : R) * c (n + d - j) = 0) →
      ∀ m ≥ d, ∑ j ∈ Finset.range (d + 1), (Q j).eval (m : R) * c (m - j) = 0 := fun c hc m hdm ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ show (Q j).eval (m : R) * c (m - j) =
      (P j).eval ((m - d : ℕ) : R) * c ((m - d) + d - j) by
        rw [hQeval j m hdm, Nat.sub_add_cancel hdm]]
    exact hc (m - d)
  exact eq_of_pRecurrence_of_eval_ne_zero_ge le_rfl (P := Q) hinit (hshift a ha) (hshift b hb)
    fun m hdm ↦ by rw [hQeval 0 m hdm]; exact hreg (m - d)

end EulerOperatorsRing

/-! ### Bridge to `TauCeti`'s `PowerSeries.IsDFinite` -/

section DFiniteBridge

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

private theorem exists_sum_smul_iterate_derivative_eq_derivative {n : ℕ}
    (p : Fin (n + 1) → k[X]) (f : K⟦X⟧) :
    ∃ q : Fin (n + 2) → k[X], q (Fin.last (n + 1)) = p (Fin.last n) ∧
      ∑ j, q j • (d⁄dX)^[j] f = d⁄dX (∑ i, p i • (d⁄dX)^[i] f) := by
  let q : Fin (n + 2) → k[X] := fun j ↦
    (if h : (j : ℕ) < n + 1 then Polynomial.derivative (p ⟨j, h⟩) else 0) +
      (if h : 0 < (j : ℕ) then p ⟨(j : ℕ) - 1, by omega⟩ else 0)
  refine ⟨q, by simp only [q, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Nat.zero_lt_succ,
    zero_add, Nat.add_sub_cancel]; rfl, ?_⟩
  simp only [q, add_smul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin (n + 2),
      (if h : (j : ℕ) < n + 1 then Polynomial.derivative (p ⟨j, h⟩) else 0) •
        (d⁄dX)^[(j : ℕ)] f =
      ∑ i : Fin (n + 1), Polynomial.derivative (p i) • (d⁄dX)^[(i : ℕ)] f := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_castSucc, i.isLt]
  have h2 : ∑ j : Fin (n + 2),
      (if h : 0 < (j : ℕ) then p ⟨(j : ℕ) - 1, by omega⟩ else 0) • (d⁄dX)^[(j : ℕ)] f =
      ∑ i : Fin (n + 1), p i • d⁄dX ((d⁄dX)^[(i : ℕ)] f) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
        Function.iterate_succ_apply']
  rw [h1, h2, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (derivative_polynomial_smul _ _).symm

private theorem exists_sum_smul_iterate_derivative_eq_iterate_derivative {n : ℕ}
    (p : Fin (n + 1) → k[X]) (f : K⟦X⟧) (m : ℕ) :
    ∃ q : Fin (n + m + 1) → k[X], q (Fin.last (n + m)) = p (Fin.last n) ∧
      ∑ j, q j • (d⁄dX)^[j] f = (d⁄dX)^[m] (∑ i, p i • (d⁄dX)^[i] f) := by
  induction m with
  | zero => exact ⟨p, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨q, hqlast, hqsum⟩ := ih
    obtain ⟨q', hq'last, hq'sum⟩ := exists_sum_smul_iterate_derivative_eq_derivative q f
    exact ⟨q', hq'last.trans hqlast,
      hq'sum.trans (by rw [hqsum, ← Function.iterate_succ_apply' (d⁄dX)])⟩

/-- **Inhomogeneous linear ODEs imply D-finiteness.** If `f : K⟦X⟧` satisfies
`∑ i : Fin (n + 1), p i • (d⁄dX)^[i] f = (c : K⟦X⟧)` with `p (Fin.last n) ≠ 0` and polynomial
right-hand side `c : K[X]`, then `f` is D-finite over `k`. -/
theorem isDFinite_of_sum_smul_iterate_derivative_eq_coe {n : ℕ}
    {p : Fin (n + 1) → k[X]} (hp : p (Fin.last n) ≠ 0) {c : K[X]} {f : K⟦X⟧}
    (hf : ∑ i, p i • (d⁄dX)^[i] f = (c : K⟦X⟧)) : IsDFinite k f := by
  obtain ⟨q, hqlast, hqsum⟩ :=
    exists_sum_smul_iterate_derivative_eq_iterate_derivative p f (c.natDegree + 1)
  refine isDFinite_def.mpr ⟨n + (c.natDegree + 1), q, by rwa [hqlast], ?_⟩
  rw [hqsum, hf, iterate_derivative_coe,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self c.natDegree), Polynomial.coe_zero]

/-- Any solution `f : k⟦X⟧` of a non-degenerate inhomogeneous first-order Euler ODE
`eulerFirstOrderOp q₀ q₁ f = (c : k⟦X⟧)` (with `q₁ ≠ 0 ∨ q₀ ≠ 0`) is D-finite over `k`. -/
theorem isDFinite_of_eulerFirstOrderOp_eq_coe {q₀ q₁ c : k[X]} {f : k⟦X⟧}
    (hf : eulerFirstOrderOp q₀ q₁ f = (c : k⟦X⟧)) (hq : q₁ ≠ 0 ∨ q₀ ≠ 0) : IsDFinite k f := by
  by_cases hq₁ : q₁ = 0
  · rw [eulerFirstOrderOp_eq_smul, hq₁, mul_zero, zero_smul, add_zero] at hf
    exact isDFinite_of_sum_smul_iterate_derivative_eq_coe (n := 0) (p := ![q₀])
      (by simpa using hq.resolve_left (not_not.mpr hq₁)) (by simpa using hf)
  · rw [eulerFirstOrderOp_eq_smul] at hf
    exact isDFinite_of_sum_smul_iterate_derivative_eq_coe (n := 1)
      (p := ![q₀, Polynomial.X * q₁]) (by simp [mul_ne_zero Polynomial.X_ne_zero hq₁])
      (by simpa [Fin.sum_univ_two] using hf)

/-- Any solution `f : k⟦X⟧` of a non-degenerate inhomogeneous second-order Euler ODE
`eulerSecondOrderOp q₀ q₁ q₂ f = (c : k⟦X⟧)` (with `q₂ ≠ 0 ∨ q₁ ≠ 0 ∨ q₀ ≠ 0`) is D-finite
over `k`. -/
theorem isDFinite_of_eulerSecondOrderOp_eq_coe {q₀ q₁ q₂ c : k[X]} {f : k⟦X⟧}
    (hf : eulerSecondOrderOp q₀ q₁ q₂ f = (c : k⟦X⟧)) (hq : q₂ ≠ 0 ∨ q₁ ≠ 0 ∨ q₀ ≠ 0) :
    IsDFinite k f := by
  by_cases hq₂ : q₂ = 0
  · rw [hq₂, eulerSecondOrderOp_zero_q2] at hf
    exact isDFinite_of_eulerFirstOrderOp_eq_coe hf (hq.resolve_left (not_not.mpr hq₂))
  · rw [eulerSecondOrderOp_eq_smul] at hf
    exact isDFinite_of_sum_smul_iterate_derivative_eq_coe (n := 2)
      (p := ![q₀, Polynomial.X * q₁, Polynomial.X ^ 2 * q₂])
      (by simp [mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) hq₂])
      (by simpa [Fin.sum_univ_three] using hf)

/-- Any solution of a non-degenerate inhomogeneous first-order Euler ODE has P-recursive
coefficients. -/
theorem exists_pRecursive_of_eulerFirstOrderOp_eq_coe {q₀ q₁ c : k[X]} {f : k⟦X⟧}
    (hf : eulerFirstOrderOp q₀ q₁ f = (c : k⟦X⟧)) (hq : q₁ ≠ 0 ∨ q₀ ≠ 0) :
    ∃ (r : ℕ) (p : Fin (r + 1) → k[X]), p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (p i).eval (n : k) • coeff (n + i) f = 0 :=
  isDFinite_iff_pRecursive.mp (isDFinite_of_eulerFirstOrderOp_eq_coe hf hq)

/-- Any solution of a non-degenerate inhomogeneous second-order Euler ODE has P-recursive
coefficients. -/
theorem exists_pRecursive_of_eulerSecondOrderOp_eq_coe {q₀ q₁ q₂ c : k[X]} {f : k⟦X⟧}
    (hf : eulerSecondOrderOp q₀ q₁ q₂ f = (c : k⟦X⟧)) (hq : q₂ ≠ 0 ∨ q₁ ≠ 0 ∨ q₀ ≠ 0) :
    ∃ (r : ℕ) (p : Fin (r + 1) → k[X]), p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (p i).eval (n : k) • coeff (n + i) f = 0 :=
  isDFinite_iff_pRecursive.mp (isDFinite_of_eulerSecondOrderOp_eq_coe hf hq)

end DFiniteBridge

/-! ### Rational partial-fraction and simple-pole residue algebraic helpers -/

section RationalPartialFraction

variable {K : Type*} [Field K]

/-- Partial-fraction decomposition for `1 / ((x - r₁) * (x - r₂))` when `r₁ ≠ r₂`. -/
theorem partialFraction_two_linear_factors {r₁ r₂ x : K}
    (hr : r₁ ≠ r₂) (hx₁ : x ≠ r₁) (hx₂ : x ≠ r₂) :
    1 / ((x - r₁) * (x - r₂)) = (r₁ - r₂)⁻¹ / (x - r₁) + (r₂ - r₁)⁻¹ / (x - r₂) := by
  have := sub_ne_zero.mpr hr; have := sub_ne_zero.mpr hr.symm
  have := sub_ne_zero.mpr hx₁; have := sub_ne_zero.mpr hx₂; field_simp; ring

/-- Partial-fraction decomposition for `1 / ((a₁ * x + b₁) * (a₂ * x + b₂))` with
`a₁ * b₂ - a₂ * b₁ ≠ 0`. -/
theorem partialFraction_two_affine_factors {a₁ b₁ a₂ b₂ x : K}
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hx₁ : a₁ * x + b₁ ≠ 0) (hx₂ : a₂ * x + b₂ ≠ 0) :
    1 / ((a₁ * x + b₁) * (a₂ * x + b₂)) =
      (a₁ / (a₁ * b₂ - a₂ * b₁)) / (a₁ * x + b₁) -
        (a₂ / (a₁ * b₂ - a₂ * b₁)) / (a₂ * x + b₂) := by
  rw [div_div, div_div, div_sub_div _ _ (mul_ne_zero hdet hx₁) (mul_ne_zero hdet hx₂),
    div_eq_div_iff (mul_ne_zero hx₁ hx₂)
      (mul_ne_zero (mul_ne_zero hdet hx₁) (mul_ne_zero hdet hx₂))]; ring

/-- Algebraic simple-pole residue `P(r) / Q(r)` of `P(x) / ((x - r) * Q(x))` at `r` (for
`Q.eval r ≠ 0`). -/
noncomputable def simplePoleResidue (P Q : K[X]) (r : K) : K := P.eval r / Q.eval r

theorem simplePoleResidue_def (P Q : K[X]) (r : K) :
    simplePoleResidue P Q r = P.eval r / Q.eval r := by rfl

@[simp] theorem simplePoleResidue_zero_left (Q : K[X]) (r : K) :
    simplePoleResidue 0 Q r = 0 := by simp [simplePoleResidue_def]

theorem simplePoleResidue_add_left (P₁ P₂ Q : K[X]) (r : K) :
    simplePoleResidue (P₁ + P₂) Q r = simplePoleResidue P₁ Q r + simplePoleResidue P₂ Q r := by
  simp [simplePoleResidue_def, add_div]

theorem simplePoleResidue_C_mul_left (c : K) (P Q : K[X]) (r : K) :
    simplePoleResidue (Polynomial.C c * P) Q r = c * simplePoleResidue P Q r := by
  simp [simplePoleResidue_def, mul_div_assoc]

/-- If `D = (X - C r) * Q`, then the simple-pole residue `P(r) / Q(r)` equals `P(r) / D'(r)`. -/
theorem simplePoleResidue_eq_div_derivative {P Q D : K[X]} {r : K}
    (hD : D = (Polynomial.X - Polynomial.C r) * Q) :
    simplePoleResidue P Q r = P.eval r / D.derivative.eval r := by
  subst hD; simp [simplePoleResidue_def, Polynomial.derivative_mul]

/-- Subtracting the simple-pole principal part leaves a polynomial multiple of `X - C r` whenever
`Q.eval r ≠ 0`. -/
theorem exists_poly_eq_simplePoleResidue_mul_add {P Q : K[X]} {r : K} (hQ : Q.eval r ≠ 0) :
    ∃ R : K[X],
      P = Polynomial.C (simplePoleResidue P Q r) * Q + (Polynomial.X - Polynomial.C r) * R := by
  have hroot : (P - Polynomial.C (simplePoleResidue P Q r) * Q).IsRoot r := by
    simp [Polynomial.IsRoot, simplePoleResidue_def, div_mul_cancel₀ _ hQ]
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  exact ⟨R, by rw [← hR]; ring⟩

/-- **Principal-part extraction at a simple pole.** If `Q.eval r ≠ 0`, then there exists
`R : K[X]` such that for all `x ≠ r` with `Q.eval x ≠ 0`,
`P(x) / ((x - r) * Q(x)) = simplePoleResidue P Q r / (x - r) + R(x) / Q(x)`. -/
theorem simplePoleResidue_eval {P Q : K[X]} {r : K} (hQ : Q.eval r ≠ 0) :
    ∃ R : K[X], ∀ x : K, x ≠ r → Q.eval x ≠ 0 →
      P.eval x / ((x - r) * Q.eval x) =
        simplePoleResidue P Q r / (x - r) + R.eval x / Q.eval x := by
  obtain ⟨R, hR⟩ := exists_poly_eq_simplePoleResidue_mul_add (P := P) hQ
  refine ⟨R, fun x hxr hQx ↦ ?_⟩
  have := sub_ne_zero.mpr hxr
  have hPeval : P.eval x = simplePoleResidue P Q r * Q.eval x + (x - r) * R.eval x := by
    simpa using congrArg (Polynomial.eval x) hR
  rw [hPeval]; field_simp

/-- **Partial-fraction decomposition over a finite set of distinct simple poles.** For any finite
set `s : Finset K` and polynomial `P : K[X]` with `P.natDegree < s.card`, evaluating at any
`x ∉ s` gives
`P(x) / ∏ r ∈ s, (x - r) = ∑ r ∈ s, (P(r) / ∏ r' ∈ s.erase r, (r - r')) / (x - r)`. -/
theorem partialFraction_prod_linear_factors [DecidableEq K] (s : Finset K) {P : K[X]}
    (hP : P.natDegree < s.card) {x : K} (hx : x ∉ s) :
    P.eval x / (∏ r ∈ s, (x - r)) =
      ∑ r ∈ s, (P.eval r / (∏ r' ∈ s.erase r, (r - r'))) / (x - r) := by
  induction s using Finset.induction_on generalizing P with
  | empty => exact absurd hP (by simp)
  | insert r₀ t hr₀ ih =>
    have hx0 : x ≠ r₀ := fun h ↦ hx (h ▸ Finset.mem_insert_self r₀ t)
    have hxt : x ∉ t := fun h ↦ hx (Finset.mem_insert_of_mem h)
    let Q : K[X] := ∏ r ∈ t, (Polynomial.X - Polynomial.C r)
    have hQdeg : Q.natDegree = t.card := by simp [Q]
    have hQeval : ∀ y : K, Q.eval y = ∏ r ∈ t, (y - r) := fun y ↦ by simp [Q, Polynomial.eval_prod]
    have hQne : ∀ y ∉ t, Q.eval y ≠ 0 := fun y hy ↦ by
      rw [hQeval, Finset.prod_ne_zero_iff]; exact fun r hr ↦ sub_ne_zero.mpr (fun h ↦ hy (h ▸ hr))
    obtain ⟨R, hR⟩ := exists_poly_eq_simplePoleResidue_mul_add (P := P) (hQne r₀ hr₀)
    have hPdeg : P.natDegree ≤ t.card := by
      rw [Finset.card_insert_of_notMem hr₀] at hP; exact Nat.lt_succ_iff.mp hP
    have hPevalx : P.eval x / ((x - r₀) * Q.eval x) =
        simplePoleResidue P Q r₀ / (x - r₀) + R.eval x / Q.eval x := by
      have := sub_ne_zero.mpr hx0; have := hQne x hxt
      rw [show P.eval x = simplePoleResidue P Q r₀ * Q.eval x + (x - r₀) * R.eval x by
        simpa using congrArg (Polynomial.eval x) hR]; field_simp
    rw [Finset.prod_insert hr₀, ← hQeval x, hPevalx, Finset.sum_insert hr₀,
      Finset.erase_insert hr₀, simplePoleResidue_def, hQeval r₀]
    congr 1
    have hPr : ∀ r ∈ t, P.eval r = (r - r₀) * R.eval r := fun r hr ↦ by
      have hQevalr : Q.eval r = 0 := by rw [hQeval]; exact Finset.prod_eq_zero hr (sub_self r)
      simpa [hQevalr] using congrArg (Polynomial.eval r) hR
    by_cases hR0 : R = 0
    · simp only [hR0, Polynomial.eval_zero, zero_div]
      exact (Finset.sum_eq_zero fun r hr ↦ by simp [hPr r hr, hR0]).symm
    · have hRdeg : R.natDegree < t.card := by
        have hle : ((Polynomial.X - Polynomial.C r₀) * R).natDegree ≤ t.card := by
          rw [eq_sub_of_add_eq' hR.symm]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le hPdeg ((Polynomial.natDegree_C_mul_le _ _).trans hQdeg.le))
        rw [(Polynomial.monic_X_sub_C r₀).natDegree_mul' hR0, Polynomial.natDegree_X_sub_C] at hle
        omega
      rw [hQeval x, ih hRdeg hxt]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrr₀ : r ≠ r₀ := fun h ↦ hr₀ (h ▸ hr)
      rw [hPr r hr, Finset.erase_insert_of_ne hrr₀.symm,
        Finset.prod_insert (fun h ↦ hr₀ (Finset.mem_of_mem_erase h)),
        mul_div_mul_left _ _ (sub_ne_zero.mpr hrr₀)]

/-- Partial-fraction decomposition for `P(x) / ((x - r₁) * (x - r₂))` when `P.natDegree ≤ 1` and
`r₁ ≠ r₂`. -/
theorem partialFraction_poly_two_linear_factors {P : K[X]} (hP : P.natDegree ≤ 1)
    {r₁ r₂ x : K} (hr : r₁ ≠ r₂) (hx₁ : x ≠ r₁) (hx₂ : x ≠ r₂) :
    P.eval x / ((x - r₁) * (x - r₂)) =
      simplePoleResidue P (Polynomial.X - Polynomial.C r₂) r₁ / (x - r₁) +
        simplePoleResidue P (Polynomial.X - Polynomial.C r₁) r₂ / (x - r₂) := by
  classical
  have hcard : ({r₁, r₂} : Finset K).card = 2 := Finset.card_pair hr
  have h := partialFraction_prod_linear_factors {r₁, r₂} (P := P) (by omega)
    (by simp [hx₁, hx₂] : x ∉ ({r₁, r₂} : Finset K))
  simpa [Finset.prod_pair hr, Finset.sum_pair hr, Finset.erase_insert_of_ne hr,
    Finset.erase_insert (by simp [hr] : r₁ ∉ ({r₂} : Finset K)), simplePoleResidue_def] using h

end RationalPartialFraction

/-! ### Positive and hypothesis-sharpness witnesses -/

section Witnesses

private theorem natDegree_one_sub_two_X_le : (1 - 2 * Polynomial.X : ℚ[X]).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (by simp)

/-- Positive witness on `ℚ⟦X⟧`: `∑ 2 ^ n X ^ n` satisfies `(-1) f + (1 - 2 X) (X f') = -1`. -/
theorem eulerFirstOrderOp_mk_two_pow :
    eulerFirstOrderOp (-1 : ℚ[X]) (1 - 2 * Polynomial.X) (mk fun n ↦ (2 : ℚ) ^ n) =
      ((-1 : ℚ[X]) : ℚ⟦X⟧) := by
  rw [← eulerSecondOrderOp_zero_q2,
    eulerSecondOrderOp_eq_coe_iff (by simp) natDegree_one_sub_two_X_le (by simp)]
  refine ⟨fun m hm ↦ by obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; simp [eulerFirstOrderOp_def],
    fun m hm ↦ ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h10 : (1 - 2 * Polynomial.X : ℚ[X]).coeff 0 = 1 := by simp
  have h11 : (1 - 2 * Polynomial.X : ℚ[X]).coeff 1 = -2 := by simp [Polynomial.coeff_one]
  simp only [eval_eulerSecondOrderRecPoly, h10, h11, Polynomial.coeff_neg, Polynomial.coeff_one,
    Polynomial.coeff_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.sub_zero, Nat.add_sub_cancel, coeff_mk, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    pow_succ]; ring

/-- Positive witness on `ℚ⟦X⟧`: `∑ 2 ^ n X ^ n` satisfies
`2 f - 2 (X f') + (1 - 2 X) (X² f'') = 2`. -/
theorem eulerSecondOrderOp_mk_two_pow :
    eulerSecondOrderOp (2 : ℚ[X]) (-2) (1 - 2 * Polynomial.X) (mk fun n ↦ (2 : ℚ) ^ n) =
      ((2 : ℚ[X]) : ℚ⟦X⟧) := by
  have h2eq : (2 : ℚ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  rw [eulerSecondOrderOp_eq_coe_iff (by simp) (by simp) natDegree_one_sub_two_X_le]
  refine ⟨fun m hm ↦ by obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; simp [eulerSecondOrderOp_def],
    fun m hm ↦ ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h2c : ∀ j, (2 : ℚ[X]).coeff (j + 1) = 0 := fun j ↦ by rw [h2eq, Polynomial.coeff_C]; simp
  have hq20 : (1 - 2 * Polynomial.X : ℚ[X]).coeff 0 = 1 := by simp
  have hq21 : (1 - 2 * Polynomial.X : ℚ[X]).coeff 1 = -2 := by simp [Polynomial.coeff_one]
  simp only [h2c, eval_eulerSecondOrderRecPoly, hq20, hq21, Polynomial.coeff_neg,
    Polynomial.coeff_ofNat_zero, Nat.sub_zero, Nat.add_sub_cancel, coeff_mk, Nat.cast_add,
    Nat.cast_one, Nat.cast_zero, pow_succ]; ring

/-- The geometric series `∑ 2 ^ n X ^ n` is D-finite over `ℚ`, deduced directly via
`isDFinite_of_eulerFirstOrderOp_eq_coe`. -/
theorem isDFinite_mk_two_pow : IsDFinite ℚ (mk fun n ↦ (2 : ℚ) ^ n) :=
  isDFinite_of_eulerFirstOrderOp_eq_coe eulerFirstOrderOp_mk_two_pow (Or.inr (by norm_num))

/-- Over any field `k` of characteristic zero, the lacunary power series `∑ m, X ^ (2 ^ m)` is
not D-finite over `k`. -/
theorem not_isDFinite_lacunary_two_pow {k : Type*} [Field k] [CharZero k] :
    ¬ IsDFinite k (mk fun n ↦ if ∃ m ≤ n, n = 2 ^ m then (1 : k) else 0) := by
  classical
  set f : k⟦X⟧ := mk fun n ↦ if ∃ m ≤ n, n = 2 ^ m then (1 : k) else 0
  intro hf
  obtain ⟨r, q, hq, hrec⟩ := isDFinite_iff_pRecursive.mp hf
  let S : Finset ℕ := Finset.Icc (r + 1) (r + 1 + (q (Fin.last r)).natDegree)
  let g : ℕ → k := fun m ↦ ((2 ^ m - r : ℕ) : k)
  have hpow_gt : ∀ m, r + 1 ≤ m → r < 2 ^ (m - 1) := fun m hm ↦ by
    have := Nat.lt_two_pow_self (n := m - 1); omega
  have hle_pow : ∀ m, r + 1 ≤ m → r ≤ 2 ^ m := fun m hm ↦ by
    have := hpow_gt m hm; have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.sub_le m 1); omega
  have hginj : Set.InjOn g (S : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' := (Finset.mem_Icc.mp (Finset.mem_coe.mp ha)).1
    have hb' := (Finset.mem_Icc.mp (Finset.mem_coe.mp hb)).1
    have hnat : 2 ^ a - r = 2 ^ b - r := Nat.cast_injective hab
    have hpow : 2 ^ a = 2 ^ b := by have := hle_pow a ha'; have := hle_pow b hb'; omega
    exact Nat.pow_right_injective (by omega : 1 < 2) hpow
  have hnot_sub : ¬ S.image g ⊆ (q (Fin.last r)).roots.toFinset := fun hsub ↦ by
    have h1 : (S.image g).card = (q (Fin.last r)).natDegree + 1 := by
      rw [Finset.card_image_of_injOn hginj]; simp only [S, Nat.card_Icc]; omega
    have h2 := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (q (Fin.last r)))
    have := Finset.card_le_card hsub; omega
  obtain ⟨_, hyS, hyR⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨m, hmS, rfl⟩ := Finset.mem_image.mp hyS
  have hm : r + 1 ≤ m := (Finset.mem_Icc.mp hmS).1
  have hne : (q (Fin.last r)).eval (g m) ≠ 0 := fun h0 ↦
    hyR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))
  set n := 2 ^ m - r
  have hnr : n + r = 2 ^ m := Nat.sub_add_cancel (hle_pow m hm)
  have hspec := hrec n
  rw [Finset.sum_eq_single (Fin.last r)] at hspec
  · have hlast : coeff (n + (Fin.last r : ℕ)) f = 1 := by
      simp only [f, coeff_mk, Fin.val_last, hnr]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, Nat.lt_two_pow_self.le, rfl⟩ h
    rw [hlast, smul_eq_mul, mul_one] at hspec; exact hne hspec
  · intro i _ hi
    have hilt : (i : ℕ) < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))
    have hlow : 2 ^ (m - 1) < n + (i : ℕ) := by
      have := hpow_gt m hm
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    have hzero : coeff (n + (i : ℕ)) f = 0 := by
      simp only [f, coeff_mk, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨j, -, hj⟩
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (hj ▸ hlow)
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (hj ▸ (by omega : n + i < 2 ^ m))
      omega
    rw [hzero, smul_zero]
  · simp

/-- Sharpness witness: dropping `q₂ ≠ 0 ∨ q₁ ≠ 0 ∨ q₀ ≠ 0` fails because `eulerSecondOrderOp 0 0 0`
annihilates the non-D-finite lacunary series `∑ m, X ^ (2 ^ m)` over `ℚ`. -/
theorem exists_eulerSecondOrderOp_zero_and_not_isDFinite :
    ∃ f : ℚ⟦X⟧, eulerSecondOrderOp 0 0 0 f = ((0 : ℚ[X]) : ℚ⟦X⟧) ∧ ¬ IsDFinite ℚ f :=
  ⟨mk fun n ↦ if ∃ m ≤ n, n = 2 ^ m then (1 : ℚ) else 0, by simp,
    not_isDFinite_lacunary_two_pow⟩

end Witnesses

end PaperLib.PowerSeries
