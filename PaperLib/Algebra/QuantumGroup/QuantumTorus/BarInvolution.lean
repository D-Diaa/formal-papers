/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.LatticeTorus
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Bar-Twist Involutions and Ordered Monomial Products for Lattice Quantum Tori

This module extends `PaperLib.Algebra.QuantumGroup.QuantumTorus.LatticeTorus` with:

1. **Univariate Laurent bar-involution, unit evaluation, and positivity**:
   `LaurentPolynomial.barEquiv` (`T n ↦ T (-n)`), `LaurentPolynomial.evalOneHom` (`T n ↦ 1`),
   and coefficientwise positivity `LaurentPolynomial.IsPositive`.
2. **Semilinear bar-twist anti-involutions and ordered monomial products**:
   `QuantumTorus.LatticeTorus.barTwistHom`, `barTwistEquiv`, `barTwist`, `laurentBarTwist`,
   and `laurentBar`; together with `orderedFormSum`, `listProd_monomial`, `monomial_listSum`,
   `finOrderedProd_monomial`, and `monomial_finSum`.
-/

public section

/-! ### 1. Univariate Laurent Polynomial Bar-Involution, Evaluation at `1`, and Positivity -/

namespace LaurentPolynomial

section BarEquiv

variable (R : Type*) [CommRing R]

/-- Bar-involution `R`-algebra equivalence `LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R`
sending `T n` to `T (-n)`. -/
noncomputable def barEquiv : LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R := invert

/-- Unapplied definitional equation for `LaurentPolynomial.barEquiv`. -/
theorem barEquiv_def : barEquiv R = invert := by with_unfolding_all rfl

/-- Evaluation equation for `LaurentPolynomial.barEquiv`. -/
theorem barEquiv_apply (p : LaurentPolynomial R) : barEquiv R p = invert p := by
  with_unfolding_all rfl

end BarEquiv

section BarEquivSimp

variable {R : Type*} [CommRing R]

/-- `barEquiv` sends the Laurent monomial `T n` to `T (-n)`. -/
@[simp, grind =] theorem barEquiv_T (n : ℤ) : barEquiv R (T n) = T (-n) := by
  rw [barEquiv_apply, invert_T]

/-- `barEquiv` fixes constant Laurent polynomials `C r`. -/
@[simp, grind =] theorem barEquiv_C (r : R) : barEquiv R (C r) = C r := by
  rw [barEquiv_apply, invert_C]

/-- The `n`-th coefficient of `barEquiv R p` is the `(-n)`-th coefficient of `p`. -/
@[simp, grind =] theorem barEquiv_coeff (p : LaurentPolynomial R) (n : ℤ) :
    (barEquiv R p).coeff n = p.coeff (-n) := by rw [barEquiv_apply, invert_apply]

/-- `barEquiv R` is self-inverse as an algebra equivalence. -/
@[simp, grind =] theorem barEquiv_symm : (barEquiv R).symm = barEquiv R := by
  with_unfolding_all rfl

/-- Applying `barEquiv R` twice yields the identity. -/
@[simp, grind =] theorem barEquiv_barEquiv (p : LaurentPolynomial R) :
    barEquiv R (barEquiv R p) = p := by rw [barEquiv_apply, barEquiv_apply, involutive_invert p]

end BarEquivSimp

section EvalOneHom

variable (R : Type*) [CommSemiring R]

/-- Evaluation at `T = 1` as an `R`-algebra homomorphism `LaurentPolynomial R →ₐ[R] R`. -/
noncomputable def evalOneHom : LaurentPolynomial R →ₐ[R] R :=
  { eval₂ (RingHom.id R) 1 with commutes' := fun r ↦ by simp [algebraMap_apply] }

/-- Definitional ring-homomorphism equation for `LaurentPolynomial.evalOneHom`. -/
theorem evalOneHom_def : (evalOneHom R).toRingHom = eval₂ (RingHom.id R) 1 := by
  with_unfolding_all rfl

/-- Applied unfolding equation for `LaurentPolynomial.evalOneHom`. -/
theorem evalOneHom_apply (p : LaurentPolynomial R) :
    evalOneHom R p = eval₂ (RingHom.id R) 1 p := by with_unfolding_all rfl

end EvalOneHom

section EvalOneHomLemmas

variable {R : Type*} [CommSemiring R]

/-- `evalOneHom` maps every monomial `T n` to `1`. -/
@[simp, grind =] theorem evalOneHom_T (n : ℤ) : evalOneHom R (T n) = 1 := by
  rw [evalOneHom_apply, eval₂_T, one_zpow, Units.val_one]

/-- `evalOneHom` maps constant Laurent polynomials `C r` to `r`. -/
@[simp, grind =] theorem evalOneHom_C (r : R) : evalOneHom R (C r) = r := by
  rw [evalOneHom_apply, eval₂_C, RingHom.id_apply]

/-- `evalOneHom` equals the finite sum of all coefficients over the support. -/
theorem evalOneHom_eq_sum (p : LaurentPolynomial R) :
    evalOneHom R p = ∑ n ∈ p.coeff.support, p.coeff n := by
  have hid : RingHom.id R = algebraMap R R := rfl
  rw [evalOneHom_apply, hid, eval₂_eq_smeval p 1, smeval_eq_sum]; simp [Finsupp.sum]

end EvalOneHomLemmas

section EvalOneBar

variable {R : Type*} [CommRing R]

/-- `evalOneHom` is invariant under `barEquiv`. -/
@[simp, grind =] theorem evalOneHom_barEquiv (p : LaurentPolynomial R) :
    evalOneHom R (barEquiv R p) = evalOneHom R p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n r => simp [map_mul]

end EvalOneBar

/-- Composing `evalOneHom R` with `barEquiv R` recovers `evalOneHom R`. -/
theorem evalOneHom_comp_barEquiv (R : Type*) [CommRing R] :
    (evalOneHom R).comp (barEquiv R).toAlgHom = evalOneHom R :=
  AlgHom.ext fun p ↦ evalOneHom_barEquiv p

section IsPositive

/-- A Laurent polynomial over an ordered commutative semiring is positive when all of its
coefficients are nonnegative. -/
def IsPositive {R : Type*} [CommSemiring R] [PartialOrder R] (p : LaurentPolynomial R) : Prop :=
  ∀ n : ℤ, 0 ≤ p.coeff n

/-- Unapplied definitional equation for `LaurentPolynomial.IsPositive`. -/
theorem isPositive_def {R : Type*} [CommSemiring R] [PartialOrder R] :
    (IsPositive (R := R)) = fun p ↦ ∀ n : ℤ, 0 ≤ p.coeff n := by with_unfolding_all rfl

/-- Characterization of `LaurentPolynomial.IsPositive` in terms of coefficients. -/
@[simp] theorem isPositive_iff {R : Type*} [CommSemiring R] [PartialOrder R]
    {p : LaurentPolynomial R} : p.IsPositive ↔ ∀ n : ℤ, 0 ≤ p.coeff n := by
  with_unfolding_all exact Iff.rfl

/-- The zero Laurent polynomial is positive. -/
theorem IsPositive.zero {R : Type*} [CommSemiring R] [PartialOrder R] :
    (0 : LaurentPolynomial R).IsPositive := fun _ ↦ le_rfl

/-- The multiplicative identity `1` is positive whenever `0 ≤ 1`. -/
theorem IsPositive.one {R : Type*} [CommSemiring R] [PartialOrder R] [ZeroLEOneClass R] :
    (1 : LaurentPolynomial R).IsPositive := by
  intro n; rw [← T_zero, T_apply]; split_ifs <;> simp

/-- Every Laurent monomial `T n` is positive whenever `0 ≤ 1`. -/
theorem IsPositive.T {R : Type*} [CommSemiring R] [PartialOrder R] [ZeroLEOneClass R]
    (n : ℤ) : (T n : LaurentPolynomial R).IsPositive := by
  intro m; rw [T_apply]; split_ifs <;> simp

/-- A constant Laurent polynomial `C r` is positive when `0 ≤ r`. -/
theorem IsPositive.C {R : Type*} [CommSemiring R] [PartialOrder R] {r : R}
    (hr : 0 ≤ r) : (C r : LaurentPolynomial R).IsPositive := by
  intro n; rw [C_apply]; split_ifs <;> [exact hr; exact le_rfl]

/-- A constant Laurent polynomial `C r` is positive if and only if `0 ≤ r`. -/
theorem isPositive_C_iff {R : Type*} [CommSemiring R] [PartialOrder R] {r : R} :
    (C r : LaurentPolynomial R).IsPositive ↔ 0 ≤ r :=
  ⟨fun h ↦ by simpa using h 0, IsPositive.C⟩

/-- Sums of positive Laurent polynomials are positive. -/
theorem IsPositive.add {R : Type*} [CommSemiring R] [PartialOrder R] [AddLeftMono R]
    {p q : LaurentPolynomial R} (hp : p.IsPositive) (hq : q.IsPositive) :
    (p + q).IsPositive := fun n ↦ by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_nonneg (hp n) (hq n)

/-- Nonnegative scalar multiples of positive Laurent polynomials are positive. -/
theorem IsPositive.smul {R : Type*} [CommSemiring R] [PartialOrder R] [PosMulMono R]
    {r : R} {p : LaurentPolynomial R} (hr : 0 ≤ r) (hp : p.IsPositive) :
    (r • p).IsPositive := fun n ↦ by
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; exact mul_nonneg hr (hp n)

/-- Products of positive Laurent polynomials over an ordered commutative semiring are positive. -/
theorem IsPositive.mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : LaurentPolynomial R} (hp : p.IsPositive) (hq : q.IsPositive) :
    (p * q).IsPositive := by
  classical
  intro n
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> [exact mul_nonneg (hp i) (hq j); exact le_rfl]

/-- Positivity is invariant under the bar-involution `barEquiv`. -/
theorem IsPositive.barEquiv {R : Type*} [CommRing R] [PartialOrder R] (p : LaurentPolynomial R) :
    (LaurentPolynomial.barEquiv R p).IsPositive ↔ p.IsPositive :=
  ⟨fun h n ↦ by simpa using h (-n), fun h n ↦ by simpa using h (-n)⟩

/-- Non-vacuity positive witness: `T 1 + T (-1)` is positive over `ℤ`. -/
theorem isPositive_T_one_add_T_neg_one : (T 1 + T (-1) : LaurentPolynomial ℤ).IsPositive :=
  IsPositive.add (IsPositive.T 1) (IsPositive.T (-1))

/-- Non-vacuity witness: `T 1 + T (-1) ≠ 0` in `LaurentPolynomial ℤ`. -/
theorem T_one_add_T_neg_one_ne_zero : (T 1 + T (-1) : LaurentPolynomial ℤ) ≠ 0 := by
  intro h; have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 1) h; simp at hc

/-- Negative non-vacuity witness: `-(1 : LaurentPolynomial ℤ)` is not positive. -/
theorem not_isPositive_neg_one : ¬(-(1 : LaurentPolynomial ℤ)).IsPositive := by
  intro h; have hc : (0 : ℤ) ≤ (-(1 : LaurentPolynomial ℤ)).coeff 0 := h 0; simp [← T_zero] at hc

end IsPositive

end LaurentPolynomial

/-! ### 2. Bar-Twist Anti-Involutions and Ordered Monomial Products -/

namespace QuantumTorus

namespace LatticeTorus

open MulOpposite

section BarTwist

variable {Λ R : Type*} [AddCommGroup Λ] [CommRing R] {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ}

private theorem toFinsupp_smul_monomial (v : Rˣ) (a : Λ) (r : R) :
    (r • (monomial a : LatticeTorus ω v)).toFinsupp = Finsupp.single a r := by
  ext b
  classical
  simp [monomial_def, Finsupp.single_apply]

private theorem ringEquiv_zpow_unit {v : Rˣ} {inv : R ≃+* R}
    (hinv_v : inv (v : R) = ((v⁻¹ : Rˣ) : R)) (k : ℤ) :
    inv ((v ^ k : Rˣ) : R) = ((v ^ (-k) : Rˣ) : R) := by
  have hiv : Units.map inv.toMonoidHom v = v⁻¹ := Units.ext hinv_v
  calc inv ((v ^ k : Rˣ) : R)
      = ((Units.map inv.toMonoidHom (v ^ k) : Rˣ) : R) := rfl
    _ = ((Units.map inv.toMonoidHom v ^ k : Rˣ) : R) := by rw [map_zpow]
    _ = ((v⁻¹ ^ k : Rˣ) : R) := by rw [hiv]
    _ = ((v ^ (-k) : Rˣ) : R) := by rw [inv_zpow, ← zpow_neg]

private noncomputable def barTwistAdd (v : Rˣ) (inv : R ≃+* R) (μ : Λ →+ ℤ) :
    LatticeTorus ω v →+ LatticeTorus ω v :=
  (Finsupp.liftAddHom fun a ↦
    ({ toFun := fun r ↦ (inv r * ((v ^ μ a : Rˣ) : R)) • monomial a
       map_zero' := by simp
       map_add' := fun r₁ r₂ ↦ by simp [add_mul, add_smul] } :
      R →+ LatticeTorus ω v)).comp
    (toFinsuppLinearEquiv ω v).toAddEquiv.toAddMonoidHom

private theorem barTwistAdd_smul_monomial (v : Rˣ) (inv : R ≃+* R) (μ : Λ →+ ℤ)
    (a : Λ) (r : R) :
    barTwistAdd (ω := ω) v inv μ (r • monomial a) =
      (inv r * ((v ^ μ a : Rˣ) : R)) • monomial a := by
  change (Finsupp.liftAddHom _) (toFinsuppLinearEquiv ω v (r • monomial a)) = _
  rw [toFinsuppLinearEquiv_apply, toFinsupp_smul_monomial, Finsupp.liftAddHom_apply_single]
  rfl

section BarTwistOps

variable (hω : IsAlternatingForm ω) (v : Rˣ) (inv : R ≃+* R)
  (hinv_v : inv (v : R) = ((v⁻¹ : Rˣ) : R)) (μ : Λ →+ ℤ)

/-- Semilinear twisted bar anti-homomorphism `LatticeTorus ω v →+* (LatticeTorus ω v)ᵐᵒᵖ`
sending `r • monomial a` to `op ((inv r * v ^ μ a) • monomial a)`. -/
noncomputable def barTwistHom : LatticeTorus ω v →+* (LatticeTorus ω v)ᵐᵒᵖ where
  toFun x := op (barTwistAdd v inv μ x)
  map_one' := by
    rw [one_def, ← one_smul R (monomial (0 : Λ)), barTwistAdd_smul_monomial]; simp [one_def]
  map_mul' x y := by
    induction x using LatticeTorus.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, op_add, hx₁, hx₂]
    | monomial_smul a r₁ =>
      induction y using LatticeTorus.induction_on with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, op_add, hy₁, hy₂]
      | monomial_smul b r₂ =>
        rw [smul_mul_assoc, mul_smul_comm, monomial_mul_monomial, smul_smul, smul_smul,
          barTwistAdd_smul_monomial, barTwistAdd_smul_monomial, barTwistAdd_smul_monomial,
          ← op_mul, smul_mul_assoc, mul_smul_comm, monomial_mul_monomial, smul_smul, smul_smul]
        congr 2
        · rw [map_mul, map_mul, map_add, zpow_add, Units.val_mul,
            ringEquiv_zpow_unit hinv_v (-ω a b), neg_neg, hω.neg_swap b a, neg_neg]
          ring
        · rw [add_comm b a]
  map_zero' := by simp
  map_add' x y := by simp [map_add]

/-- Underlying endomap `LatticeTorus ω v → LatticeTorus ω v` of `barTwistHom`. -/
noncomputable def barTwist (x : LatticeTorus ω v) : LatticeTorus ω v :=
  unop (barTwistHom hω v inv hinv_v μ x)

/-- Definitional unfolding of `barTwist` in terms of `barTwistHom`. -/
theorem barTwist_def :
    barTwist hω v inv hinv_v μ = fun x ↦ unop (barTwistHom hω v inv hinv_v μ x) := by
  with_unfolding_all rfl

/-- Applying `barTwistHom` is `op ∘ barTwist`. -/
theorem barTwistHom_apply (x : LatticeTorus ω v) :
    barTwistHom hω v inv hinv_v μ x = op (barTwist hω v inv hinv_v μ x) := by
  with_unfolding_all rfl

private theorem barTwist_smul_monomial (a : Λ) (r : R) :
    barTwist hω v inv hinv_v μ (r • monomial a) =
      (inv r * ((v ^ μ a : Rˣ) : R)) • monomial a := by
  with_unfolding_all exact barTwistAdd_smul_monomial v inv μ a r

/-- `barTwist` scales `monomial a` by `v ^ μ a`. -/
@[simp, grind =] theorem barTwist_monomial (a : Λ) :
    barTwist hω v inv hinv_v μ (monomial a) = ((v ^ μ a : Rˣ) : R) • monomial a := by
  conv_lhs => rw [← one_smul R (monomial a)]
  rw [barTwist_smul_monomial, map_one, one_mul]

/-- `barTwist` preserves addition. -/
@[simp, grind =] theorem barTwist_add (x y : LatticeTorus ω v) :
    barTwist hω v inv hinv_v μ (x + y) =
      barTwist hω v inv hinv_v μ x + barTwist hω v inv hinv_v μ y := by simp [barTwist_def]

/-- `barTwist` preserves negation. -/
@[simp, grind =] theorem barTwist_neg (x : LatticeTorus ω v) :
    barTwist hω v inv hinv_v μ (-x) = -barTwist hω v inv hinv_v μ x := by simp [barTwist_def]

/-- `barTwist` preserves subtraction. -/
@[simp, grind =] theorem barTwist_sub (x y : LatticeTorus ω v) :
    barTwist hω v inv hinv_v μ (x - y) =
      barTwist hω v inv hinv_v μ x - barTwist hω v inv hinv_v μ y := by simp [barTwist_def]

/-- `barTwist` sends `0` to `0`. -/
@[simp, grind =] theorem barTwist_zero : barTwist hω v inv hinv_v μ 0 = 0 := by simp [barTwist_def]

/-- `barTwist` fixes `1`. -/
@[simp, grind =] theorem barTwist_one : barTwist hω v inv hinv_v μ 1 = 1 := by simp [barTwist_def]

/-- `barTwist` reverses multiplication: `barTwist (x * y) = barTwist y * barTwist x`. -/
@[simp, grind =] theorem barTwist_mul (x y : LatticeTorus ω v) :
    barTwist hω v inv hinv_v μ (x * y) =
      barTwist hω v inv hinv_v μ y * barTwist hω v inv hinv_v μ x := by
  simp [barTwist_def, map_mul, unop_mul]

/-- `barTwist` is `inv`-semilinear with respect to `R`-scalar multiplication. -/
@[simp, grind =] theorem barTwist_smul (r : R) (x : LatticeTorus ω v) :
    barTwist hω v inv hinv_v μ (r • x) = inv r • barTwist hω v inv hinv_v μ x := by
  induction x using LatticeTorus.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => rw [smul_add, barTwist_add, hx₁, hx₂, barTwist_add, smul_add]
  | monomial_smul a s =>
    rw [smul_smul, barTwist_smul_monomial, barTwist_smul_monomial, smul_smul, map_mul, mul_assoc]

/-- Exact coefficient formula for `barTwist`. -/
theorem coeff_barTwist (x : LatticeTorus ω v) (a : Λ) :
    coeff a (barTwist hω v inv hinv_v μ x) = inv (coeff a x) * ((v ^ μ a : Rˣ) : R) := by
  induction x using LatticeTorus.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => rw [barTwist_add, map_add, map_add, hx₁, hx₂, map_add, add_mul]
  | monomial_smul b r =>
    classical
    rw [barTwist_smul_monomial, map_smul, map_smul, coeff_monomial, smul_eq_mul, smul_eq_mul]
    split_ifs with hba <;> [(subst hba; simp); simp]

/-- `barTwist` is always injective. -/
theorem barTwist_injective : Function.Injective (barTwist hω v inv hinv_v μ) := by
  intro x y hxy; ext a
  have hc := congrArg (coeff a) hxy
  rw [coeff_barTwist, coeff_barTwist] at hc
  have hm := congrArg (· * ((v ^ (-μ a) : Rˣ) : R)) hc
  rw [mul_assoc, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, mul_one, mul_one] at hm
  exact inv.injective hm

/-- `barTwistHom` is injective. -/
theorem barTwistHom_injective : Function.Injective (barTwistHom hω v inv hinv_v μ) := by
  intro x y hxy
  exact barTwist_injective hω v inv hinv_v μ
    (op_injective (by simpa only [barTwistHom_apply] using hxy))

/-- When `inv` is an involution, `barTwist` is an involution on `LatticeTorus ω v`. -/
@[simp, grind =] theorem barTwist_barTwist (hinv_invol : ∀ r, inv (inv r) = r)
    (x : LatticeTorus ω v) :
    barTwist hω v inv hinv_v μ (barTwist hω v inv hinv_v μ x) = x := by
  ext a
  rw [coeff_barTwist, coeff_barTwist, map_mul, hinv_invol, ringEquiv_zpow_unit hinv_v (μ a),
    mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]

/-- When `inv` is an involution, `barTwistHom` promotes to a ring equivalence
`LatticeTorus ω v ≃+* (LatticeTorus ω v)ᵐᵒᵖ`. -/
noncomputable def barTwistEquiv (hinv_invol : ∀ r, inv (inv r) = r) :
    LatticeTorus ω v ≃+* (LatticeTorus ω v)ᵐᵒᵖ where
  toFun x := barTwistHom hω v inv hinv_v μ x
  invFun y := barTwist hω v inv hinv_v μ (unop y)
  left_inv x := by
    change barTwist hω v inv hinv_v μ (unop (barTwistHom hω v inv hinv_v μ x)) = x
    rw [barTwistHom_apply, unop_op, barTwist_barTwist hω v inv hinv_v μ hinv_invol x]
  right_inv y := by
    change barTwistHom hω v inv hinv_v μ (barTwist hω v inv hinv_v μ (unop y)) = y
    rw [barTwistHom_apply, barTwist_barTwist hω v inv hinv_v μ hinv_invol, op_unop]
  map_mul' x y := (barTwistHom hω v inv hinv_v μ).map_mul x y
  map_add' x y := (barTwistHom hω v inv hinv_v μ).map_add x y

/-- Forward evaluation of `barTwistEquiv`. -/
theorem barTwistEquiv_apply (hinv_invol : ∀ r, inv (inv r) = r) (x : LatticeTorus ω v) :
    barTwistEquiv hω v inv hinv_v μ hinv_invol x =
      barTwistHom hω v inv hinv_v μ x := by with_unfolding_all rfl

/-- Inverse evaluation of `barTwistEquiv`. -/
theorem barTwistEquiv_symm_apply (hinv_invol : ∀ r, inv (inv r) = r)
    (y : (LatticeTorus ω v)ᵐᵒᵖ) :
    (barTwistEquiv hω v inv hinv_v μ hinv_invol).symm y =
      barTwist hω v inv hinv_v μ (unop y) := by with_unfolding_all rfl

/-- Underlying `RingHom` of `barTwistEquiv`. -/
theorem barTwistEquiv_toRingHom (hinv_invol : ∀ r, inv (inv r) = r) :
    (barTwistEquiv hω v inv hinv_v μ hinv_invol).toRingHom =
      barTwistHom hω v inv hinv_v μ := by with_unfolding_all rfl

end BarTwistOps

end BarTwist

section LaurentBar

variable {Λ : Type*} [AddCommGroup Λ] {ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ}

private theorem barEquiv_laurentTUnit :
    (LaurentPolynomial.barEquiv ℤ).toRingEquiv (laurentTUnit : LaurentPolynomial ℤ) =
      ((laurentTUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
  change LaurentPolynomial.barEquiv ℤ (LaurentPolynomial.T 1) = LaurentPolynomial.T (-1); simp

/-- Twisted bar anti-involution on `LatticeTorus ω laurentTUnit` over `LaurentPolynomial ℤ`
induced by `LaurentPolynomial.barEquiv ℤ` and `μ : Λ →+ ℤ`. -/
noncomputable def laurentBarTwist (hω : IsAlternatingForm ω) (μ : Λ →+ ℤ) :
    LatticeTorus ω laurentTUnit ≃+* (LatticeTorus ω laurentTUnit)ᵐᵒᵖ :=
  barTwistEquiv hω laurentTUnit (LaurentPolynomial.barEquiv ℤ).toRingEquiv
    barEquiv_laurentTUnit μ (fun p ↦ LaurentPolynomial.barEquiv_barEquiv p)

/-- Unapplied definitional unfolding of `laurentBarTwist`. -/
theorem laurentBarTwist_def (hω : IsAlternatingForm ω) (μ : Λ →+ ℤ) :
    laurentBarTwist hω μ =
      barTwistEquiv hω laurentTUnit (LaurentPolynomial.barEquiv ℤ).toRingEquiv
        (by
          change LaurentPolynomial.barEquiv ℤ (LaurentPolynomial.T 1) = LaurentPolynomial.T (-1)
          simp)
        μ (fun p ↦ LaurentPolynomial.barEquiv_barEquiv p) := by
  with_unfolding_all rfl

/-- Evaluation of `laurentBarTwist` in terms of `barTwist`. -/
theorem laurentBarTwist_apply (hω : IsAlternatingForm ω) (μ : Λ →+ ℤ)
    (x : LatticeTorus ω laurentTUnit) :
    laurentBarTwist hω μ x =
      op (barTwist hω laurentTUnit (LaurentPolynomial.barEquiv ℤ).toRingEquiv
        (by
          change LaurentPolynomial.barEquiv ℤ (LaurentPolynomial.T 1) = LaurentPolynomial.T (-1)
          simp)
        μ x) := by
  with_unfolding_all rfl

/-- Action of `laurentBarTwist` on a Weyl-ordered monomial `monomial a`. -/
@[simp, grind =] theorem laurentBarTwist_monomial (hω : IsAlternatingForm ω) (μ : Λ →+ ℤ)
    (a : Λ) :
    laurentBarTwist hω μ (monomial a) = op (((laurentTUnit ^ μ a :
      (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) • monomial a) := by
  rw [laurentBarTwist_apply, barTwist_monomial]

/-- Canonical untwisted bar anti-involution on `LatticeTorus ω laurentTUnit` fixing monomials
and inverting `T ↦ T⁻¹` in coefficients. -/
noncomputable def laurentBar (hω : IsAlternatingForm ω) (x : LatticeTorus ω laurentTUnit) :
    LatticeTorus ω laurentTUnit :=
  unop (laurentBarTwist hω 0 x)

/-- Definitional unfolding of `laurentBar`. -/
theorem laurentBar_def (hω : IsAlternatingForm ω) (x : LatticeTorus ω laurentTUnit) :
    laurentBar hω x = unop (laurentBarTwist hω 0 x) := by with_unfolding_all rfl

/-- `laurentBar` fixes every Weyl-ordered monomial `monomial a`. -/
@[simp, grind =] theorem laurentBar_monomial (hω : IsAlternatingForm ω) (a : Λ) :
    laurentBar hω (monomial a) = monomial a := by simp [laurentBar_def]

/-- `laurentBar` is `barEquiv ℤ`-semilinear over `LaurentPolynomial ℤ`. -/
@[simp, grind =] theorem laurentBar_smul (hω : IsAlternatingForm ω) (p : LaurentPolynomial ℤ)
    (x : LatticeTorus ω laurentTUnit) :
    laurentBar hω (p • x) = LaurentPolynomial.barEquiv ℤ p • laurentBar hω x := by
  rw [laurentBar_def, laurentBarTwist_apply, unop_op, barTwist_smul, AlgEquiv.coe_toRingEquiv,
    ← unop_op (barTwist _ _ _ _ _ x), ← laurentBarTwist_apply, ← laurentBar_def]

/-- `laurentBar` preserves addition. -/
@[simp, grind =] theorem laurentBar_add (hω : IsAlternatingForm ω)
    (x y : LatticeTorus ω laurentTUnit) :
    laurentBar hω (x + y) = laurentBar hω x + laurentBar hω y := by simp [laurentBar_def]

/-- `laurentBar` preserves negation. -/
@[simp, grind =] theorem laurentBar_neg (hω : IsAlternatingForm ω)
    (x : LatticeTorus ω laurentTUnit) :
    laurentBar hω (-x) = -laurentBar hω x := by simp [laurentBar_def]

/-- `laurentBar` preserves subtraction. -/
@[simp, grind =] theorem laurentBar_sub (hω : IsAlternatingForm ω)
    (x y : LatticeTorus ω laurentTUnit) :
    laurentBar hω (x - y) = laurentBar hω x - laurentBar hω y := by simp [laurentBar_def]

/-- `laurentBar` sends `0` to `0`. -/
@[simp, grind =] theorem laurentBar_zero (hω : IsAlternatingForm ω) : laurentBar hω 0 = 0 := by
  simp [laurentBar_def]

/-- `laurentBar` fixes `1`. -/
@[simp, grind =] theorem laurentBar_one (hω : IsAlternatingForm ω) : laurentBar hω 1 = 1 := by
  simp [laurentBar_def]

/-- `laurentBar` reverses multiplication. -/
@[simp, grind =] theorem laurentBar_mul (hω : IsAlternatingForm ω)
    (x y : LatticeTorus ω laurentTUnit) :
    laurentBar hω (x * y) = laurentBar hω y * laurentBar hω x := by
  simp [laurentBar_def, unop_mul]

/-- `laurentBar` is an involution. -/
@[simp, grind =] theorem laurentBar_laurentBar (hω : IsAlternatingForm ω)
    (x : LatticeTorus ω laurentTUnit) :
    laurentBar hω (laurentBar hω x) = x := by
  rw [laurentBar_def, laurentBar_def, laurentBarTwist_apply, laurentBarTwist_apply, unop_op,
    unop_op]
  exact barTwist_barTwist hω laurentTUnit (LaurentPolynomial.barEquiv ℤ).toRingEquiv _ 0
    (fun p ↦ LaurentPolynomial.barEquiv_barEquiv p) x

end LaurentBar

section OrderedMonomialProd

variable {Λ R : Type*} [AddCommGroup Λ] [CommRing R]

/-- Accumulated upper-triangular bilinear pairing `∑_{i < j} ω (L[i]) (L[j])` governing the
`v`-power discrepancy between an ordered product of Laurent monomials and `monomial L.sum`. -/
def orderedFormSum (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) : List Λ → ℤ
  | [] => 0
  | a :: L => ω a L.sum + orderedFormSum ω L

/-- `orderedFormSum` vanishes on the empty list. -/
@[simp, grind =] theorem orderedFormSum_nil (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) :
    orderedFormSum ω [] = 0 := by with_unfolding_all rfl

/-- Recursive step for `orderedFormSum` on a cons list `a :: L`. -/
@[simp, grind =] theorem orderedFormSum_cons (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (a : Λ) (L : List Λ) :
    orderedFormSum ω (a :: L) = ω a L.sum + orderedFormSum ω L := by with_unfolding_all rfl

/-- `orderedFormSum` vanishes on a singleton list. -/
theorem orderedFormSum_singleton (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (a : Λ) :
    orderedFormSum ω [a] = 0 := by simp

/-- Append formula for `orderedFormSum`:
`orderedFormSum ω (L₁ ++ L₂) = orderedFormSum ω L₁ + ω L₁.sum L₂.sum + orderedFormSum ω L₂`. -/
theorem orderedFormSum_append (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (L₁ L₂ : List Λ) :
    orderedFormSum ω (L₁ ++ L₂) =
      orderedFormSum ω L₁ + ω L₁.sum L₂.sum + orderedFormSum ω L₂ := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih =>
    simp only [List.cons_append, orderedFormSum_cons, List.sum_cons, List.sum_append,
      map_add, LinearMap.add_apply, ih]
    ring

private theorem list_sum_eq_fin_sum (L : List Λ) :
    L.sum = ∑ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    rfl

/-- `orderedFormSum ω L` equals the double sum `∑ i, ∑ j, if i < j then ω (L[i]) (L[j]) else 0`
over `Fin L.length`. -/
theorem orderedFormSum_eq_sum (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (L : List Λ) :
    orderedFormSum ω L =
      ∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then ω L[i] L[j] else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [orderedFormSum_cons]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (L.length + 1),
        if (0 : Fin (L.length + 1)) < j then ω (a :: L)[(0 : Fin (L.length + 1))]
          (a :: L)[j] else 0) = ω a L.sum := by
      rw [Fin.sum_univ_succ]
      simp only [lt_self_iff_false, ↓reduceIte, Fin.succ_pos, zero_add]
      rw [list_sum_eq_fin_sum L, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ rfl
    have htail : (∑ i : Fin L.length, ∑ j : Fin (L.length + 1),
        if i.succ < j then ω (a :: L)[i.succ] (a :: L)[j] else 0) =
        orderedFormSum ω L := by
      rw [ih]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [h0, htail]

/-- `orderedFormSum` evaluated on `List.ofFn a`. -/
theorem orderedFormSum_ofFn (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) {n : ℕ} (a : Fin n → Λ) :
    orderedFormSum ω (List.ofFn a) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then ω (a i) (a j) else 0 := by
  rw [orderedFormSum_eq_sum]
  let e : Fin (List.ofFn a).length ≃ Fin n := finCongr (List.length_ofFn (f := a))
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [e, Fin.cast_lt_cast]

/-- Ordered product of a list of Weyl-ordered monomials in `LatticeTorus ω v`. -/
theorem listProd_monomial (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (L : List Λ) :
    (L.map (monomial : Λ → LatticeTorus ω v)).prod =
      ((v ^ (-orderedFormSum ω L) : Rˣ) : R) • monomial L.sum := by
  induction L with
  | nil => simp [one_def]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, mul_smul_comm, monomial_mul_monomial, smul_smul,
      orderedFormSum_cons, List.sum_cons, neg_add, zpow_add, Units.val_mul, mul_comm]

/-- Inverse ordered-product expansion expressing `monomial L.sum` in terms of
`(L.map monomial).prod`. -/
theorem monomial_listSum (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) (L : List Λ) :
    (monomial L.sum : LatticeTorus ω v) =
      ((v ^ orderedFormSum ω L : Rˣ) : R) • (L.map (monomial : Λ → LatticeTorus ω v)).prod := by
  rw [listProd_monomial, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- Ordered `Fin n` product of Weyl-ordered monomials in `LatticeTorus ω v`. -/
theorem finOrderedProd_monomial (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) {n : ℕ} (a : Fin n → Λ) :
    (List.ofFn fun i : Fin n ↦ (monomial (a i) : LatticeTorus ω v)).prod =
      ((v ^ (-(∑ i : Fin n, ∑ j : Fin n, if i < j then ω (a i) (a j) else 0)) : Rˣ) : R) •
        monomial (∑ i : Fin n, a i) := by
  have hmap : (List.ofFn fun i : Fin n ↦ (monomial (a i) : LatticeTorus ω v)) =
      (List.ofFn a).map (monomial : Λ → LatticeTorus ω v) := by
    rw [List.map_ofFn]; rfl
  rw [hmap, listProd_monomial, orderedFormSum_ofFn, List.sum_ofFn]

/-- Inverse `Fin n` ordered-product expansion expressing `monomial (∑ i, a i)` in terms of
`(List.ofFn fun i ↦ monomial (a i)).prod`. -/
theorem monomial_finSum (ω : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (v : Rˣ) {n : ℕ} (a : Fin n → Λ) :
    (monomial (∑ i : Fin n, a i) : LatticeTorus ω v) =
      ((v ^ (∑ i : Fin n, ∑ j : Fin n, if i < j then ω (a i) (a j) else 0) : Rˣ) : R) •
        (List.ofFn fun i : Fin n ↦ (monomial (a i) : LatticeTorus ω v)).prod := by
  rw [finOrderedProd_monomial, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul]

end OrderedMonomialProd

end LatticeTorus

end QuantumTorus
