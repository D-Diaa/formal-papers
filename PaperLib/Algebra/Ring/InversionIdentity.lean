/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import PaperLib.Algebra.DivisionRing.CharNeTwo
import PaperLib.Algebra.DivisionRing.CharTwo

/-!
# Additive Inversion-Power Identities, Unit-Conjugation Transport, and Division-Ring Classification

This module develops general semiring and ring infrastructure for rational and inversion-power
functional identities on additive endomorphisms `f, g : R →+ R`, together with the unconditional
all-characteristic classification of `f(x) = x^n g(x⁻¹)` (`x ≠ 0`) on noncommutative division
rings, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Unit conjugation on additive endomorphisms** (`PaperLib.AddEquiv.conjAddEndEquiv`): the left
   action of `Rˣ` by additive automorphisms `(conjAddEndEquiv u f) X = u * f (u⁻¹ * X * u) * u⁻¹`,
   preserving the right-multiplication form `∀ X, f X = X * f 1`.
2. **Right-multiplication residual** (`PaperLib.AddMonoidHom.mulRightResidual`): the additive
   projection `f ↦ (X ↦ f X - X * f 1)` measuring the obstruction to right-multiplication form,
   together with its unit-conjugation equivariance.
3. **Inversion-power functional identity algebra**: symmetry, sum/difference symmetrization,
   right-multiplication specialization, residual preservation at exponent `2`, and unit-conjugation
   invariance for identities of the form `∀ u : Rˣ, f u = (u : R) ^ n * g (u⁻¹ : Rˣ)`.
4. **Non-involution witnesses in noncommutative division rings**: every noncommutative division
   ring admits a nonzero element `a` with `a ^ 2 ≠ 1`, together with sharp commutative
   counterexamples on `ZMod 2` and `ZMod 3` and noncommutative matrix witnesses for unit
   conjugation and residuals.
5. **Unconditional all-characteristic classification on noncommutative division rings**: combining
   `PaperLib.Algebra.DivisionRing.CharNeTwo` and `PaperLib.Algebra.DivisionRing.CharTwo`, every
   pair of additive maps `f, g : D →+ D` on a noncommutative division ring `D` of arbitrary
   characteristic satisfying `f x = x ^ n * g x⁻¹` (`x ≠ 0`) satisfies `f = g`, `f x = x * f 1`,
   `g x = x * g 1`, and `f = g = 0` whenever `n ≠ 2`.

## Main definitions

* `PaperLib.AddEquiv.conjAddEndEquiv`: unit-conjugation additive automorphism group action of
  `Rˣ` on `R →+ R`.
* `PaperLib.AddMonoidHom.mulRightResidual`: right-multiplication residual `X ↦ f X - X * f 1` of
  an additive endomorphism `f : R →+ R`.

## Main results

* `PaperLib.AddEquiv.conjAddEndEquiv_apply`, `PaperLib.AddEquiv.conjAddEndEquiv_symm`,
  `PaperLib.AddEquiv.conjAddEndEquiv_symm_apply`, `PaperLib.AddEquiv.conjAddEndEquiv_one`,
  `PaperLib.AddEquiv.conjAddEndEquiv_mul`, `PaperLib.AddEquiv.conjAddEndEquiv_apply_one`,
  `PaperLib.AddEquiv.conjAddEndEquiv_apply_eq_mul_apply_one_iff`: functoriality and
  right-multiplication invariance of unit conjugation.
* `PaperLib.AddMonoidHom.mulRightResidual_apply`, `PaperLib.AddMonoidHom.mulRightResidual_one`,
  `PaperLib.AddMonoidHom.mulRightResidual_eq_zero_iff`,
  `PaperLib.AddMonoidHom.mulRightResidual_apply_eq_zero_iff`,
  `PaperLib.AddMonoidHom.mulRightResidual_conjAddEndEquiv`: right-multiplication residual API and
  conjugation equivariance.
* `PaperLib.AddMonoidHom.symm_of_apply_eq_pow_mul_inv`,
  `PaperLib.AddMonoidHom.apply_eq_pow_mul_inv_comm`,
  `PaperLib.AddMonoidHom.add_apply_eq_pow_mul_self_inv`,
  `PaperLib.AddMonoidHom.sub_apply_add_pow_mul_self_inv`,
  `PaperLib.AddMonoidHom.mulRight_apply_eq_sq_mul_inv`,
  `PaperLib.AddMonoidHom.mulRight_apply_eq_pow_mul_inv_iff`,
  `PaperLib.AddMonoidHom.mulRightResidual_apply_eq_sq_mul_inv`,
  `PaperLib.AddMonoidHom.conjAddEndEquiv_apply_eq_pow_mul_inv`: inversion-power identity algebra
  over semirings and rings.
* `PaperLib.DivisionRing.exists_ne_zero_sq_ne_one_of_not_isMulCommutative`,
  `PaperLib.DivisionRing.forall_sq_eq_one_of_ne_zero_zmod_three`,
  `PaperLib.DivisionRing.forall_sq_eq_one_of_ne_zero_zmod_two`,
  `PaperLib.AddEquiv.exists_conjAddEndEquiv_ne_and_mulRightResidual_eq_zero`,
  `PaperLib.AddMonoidHom.exists_mulRightResidual_ne_zero`: non-involution existence, sharpness, and
  noncommutative ring witnesses.
* `PaperLib.DivisionRing.eq_of_apply_eq_pow_mul_inv`,
  `PaperLib.DivisionRing.eq_zero_of_apply_eq_pow_mul_self_inv`,
  `PaperLib.DivisionRing.apply_eq_mul_apply_one_of_apply_eq_pow_mul_self_inv`,
  `PaperLib.DivisionRing.eq_zero_of_apply_eq_pow_mul_inv_left`,
  `PaperLib.DivisionRing.eq_zero_of_apply_eq_pow_mul_inv_right`,
  `PaperLib.DivisionRing.apply_eq_mul_apply_one_of_apply_eq_pow_mul_inv_left`,
  `PaperLib.DivisionRing.apply_eq_mul_apply_one_of_apply_eq_pow_mul_inv_right`: unconditional
  all-characteristic classification of `f(x) = x^n g(x⁻¹)` on noncommutative division rings.

## References

* L.-K. Hua, *On the automorphisms of a sfield*, Proc. Natl. Acad. Sci. USA **35** (1949),
  386–389, doi:10.1073/pnas.35.7.386.
* L.-K. Hua, *Some properties of a sfield*, Proc. Natl. Acad. Sci. USA **35** (1949), 533–537,
  doi:10.1073/pnas.35.9.533.
* N. Jacobson, *Structure of Rings*, Colloquium Publications **37**, American Mathematical
  Society, Providence, RI, 1956, doi:10.1090/coll/037.
* M. Brešar and J. Vukman, *On some additive mappings in rings with involution*, Aequationes
  Math. **38** (1989), 178–185, doi:10.1007/bf01840003.
* M. Brešar, *Centralizing mappings and derivations in prime rings*, J. Algebra **156** (1993),
  385–394, doi:10.1006/jabr.1993.1080.
* I. Herstein, *Noncommutative Rings*, Carus Mathematical Monographs, American Mathematical
  Society, 1994, doi:10.5948/upo9781614440154, ISBN 978-0-88385-015-2.
* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Encyclopedia of Mathematics and
  its Applications **57**, Cambridge University Press, 1995, doi:10.1017/cbo9781139087193.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, 2001, doi:10.1007/978-1-4419-8616-0.
* M. Brešar, *Introduction to Noncommutative Algebra*, Universitext, Springer, 2014,
  doi:10.1007/978-3-319-08693-4.

## Tags

inversion identity, functional equation, additive endomorphism, unit conjugation, division ring,
noncommutative ring
-/

public section

namespace PaperLib

/-! ### Unit conjugation on additive endomorphisms -/

namespace AddEquiv

section Semiring

variable {R : Type*} [Semiring R]

/-- **Unit conjugation on additive endomorphisms**: for a unit `u : Rˣ` of a semiring `R`, the
additive automorphism of `R →+ R` sending `f` to `X ↦ u * f (u⁻¹ * X * u) * u⁻¹`. -/
@[expose]
def conjAddEndEquiv (u : Rˣ) : (R →+ R) ≃+ (R →+ R) where
  toFun f :=
    { toFun := fun X ↦ (u : R) * f ((u⁻¹ : Rˣ) * X * (u : R)) * (u⁻¹ : Rˣ)
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [mul_add, add_mul] }
  invFun f :=
    { toFun := fun X ↦ (u⁻¹ : Rˣ) * f ((u : R) * X * (u⁻¹ : Rˣ)) * (u : R)
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [mul_add, add_mul] }
  left_inv f := by
    ext X
    simp [mul_assoc]
  right_inv f := by
    ext X
    simp [mul_assoc]
  map_add' f g := by
    ext X
    simp [mul_add, add_mul]

/-- Definitional underlying function of `PaperLib.AddEquiv.conjAddEndEquiv u f`. -/
theorem conjAddEndEquiv_def (u : Rˣ) (f : R →+ R) :
    (conjAddEndEquiv u f : R → R) =
      fun X ↦ (u : R) * f ((u⁻¹ : Rˣ) * X * (u : R)) * (u⁻¹ : Rˣ) :=
  rfl

/-- Pointwise evaluation of `PaperLib.AddEquiv.conjAddEndEquiv u f`. -/
@[simp, grind =]
theorem conjAddEndEquiv_apply (u : Rˣ) (f : R →+ R) (X : R) :
    conjAddEndEquiv u f X = (u : R) * f ((u⁻¹ : Rˣ) * X * (u : R)) * (u⁻¹ : Rˣ) :=
  rfl

/-- The inverse of `PaperLib.AddEquiv.conjAddEndEquiv u` is conjugation by `u⁻¹`. -/
@[simp]
theorem conjAddEndEquiv_symm (u : Rˣ) :
    (conjAddEndEquiv u).symm = conjAddEndEquiv u⁻¹ := by
  ext f X
  rfl

/-- Pointwise evaluation of `(PaperLib.AddEquiv.conjAddEndEquiv u).symm f`. -/
@[simp, grind =]
theorem conjAddEndEquiv_symm_apply (u : Rˣ) (f : R →+ R) (X : R) :
    (conjAddEndEquiv u).symm f X = (u⁻¹ : Rˣ) * f ((u : R) * X * (u⁻¹ : Rˣ)) * (u : R) :=
  rfl

/-- Conjugation by the identity unit `1 : Rˣ` is the identity automorphism of `R →+ R`. -/
@[simp]
theorem conjAddEndEquiv_one :
    conjAddEndEquiv (1 : Rˣ) = _root_.AddEquiv.refl (R →+ R) := by
  ext f X
  simp

/-- Unit conjugation defines a left group action of `Rˣ` on `R →+ R`. -/
theorem conjAddEndEquiv_mul (u v : Rˣ) :
    conjAddEndEquiv (u * v) = (conjAddEndEquiv v).trans (conjAddEndEquiv u) := by
  ext f X
  simp [mul_assoc]

/-- Evaluating `PaperLib.AddEquiv.conjAddEndEquiv u f` at `1` conjugates `f 1` by `u`. -/
@[simp high, grind =]
theorem conjAddEndEquiv_apply_one (u : Rˣ) (f : R →+ R) :
    conjAddEndEquiv u f 1 = (u : R) * f 1 * (u⁻¹ : Rˣ) := by
  simp

/-- Conjugating an additive endomorphism by a unit preserves and reflects right-multiplication
form `∀ X, f X = X * f 1`. -/
theorem conjAddEndEquiv_apply_eq_mul_apply_one_iff (u : Rˣ) (f : R →+ R) :
    (∀ X : R, conjAddEndEquiv u f X = X * conjAddEndEquiv u f 1) ↔
      (∀ X : R, f X = X * f 1) := by
  have imp : ∀ (v : Rˣ) (g : R →+ R),
      (∀ X : R, g X = X * g 1) →
      ∀ X : R, conjAddEndEquiv v g X = X * conjAddEndEquiv v g 1 := by
    intro v g hg X
    rw [conjAddEndEquiv_apply, hg ((v⁻¹ : Rˣ) * X * (v : R)), conjAddEndEquiv_apply_one]
    simp [mul_assoc]
  refine ⟨fun h X ↦ ?_, imp u f⟩
  have h' := imp u⁻¹ (conjAddEndEquiv u f) h X
  simpa only [← conjAddEndEquiv_symm, _root_.AddEquiv.symm_apply_apply] using h'

end Semiring

end AddEquiv

/-! ### Right-multiplication residual -/

namespace AddMonoidHom

section Ring

variable {R : Type*} [Ring R]

/-- **Right-multiplication residual**: given an additive endomorphism `f : R →+ R` of a ring `R`,
the additive endomorphism `X ↦ f X - X * f 1` measuring the deviation of `f` from right
multiplication by `f 1`. -/
@[expose]
def mulRightResidual (f : R →+ R) : R →+ R :=
  f - _root_.AddMonoidHom.mulRight (f 1)

/-- Definitional formula for `PaperLib.AddMonoidHom.mulRightResidual`. -/
theorem mulRightResidual_def (f : R →+ R) :
    mulRightResidual f = f - _root_.AddMonoidHom.mulRight (f 1) :=
  rfl

/-- Pointwise evaluation of `PaperLib.AddMonoidHom.mulRightResidual f`. -/
@[simp, grind =]
theorem mulRightResidual_apply (f : R →+ R) (X : R) :
    mulRightResidual f X = f X - X * f 1 :=
  rfl

/-- The right-multiplication residual vanishes at `1`. -/
@[simp high, grind =]
theorem mulRightResidual_one (f : R →+ R) :
    mulRightResidual f 1 = 0 := by
  simp

/-- The right-multiplication residual of `f` vanishes identically if and only if
`f X = X * f 1` for all `X : R`. -/
theorem mulRightResidual_eq_zero_iff (f : R →+ R) :
    mulRightResidual f = 0 ↔ ∀ X : R, f X = X * f 1 := by
  simp [DFunLike.ext_iff, sub_eq_zero]

/-- Pointwise vanishing of `mulRightResidual f X` is equivalent to `f X = X * f 1`. -/
theorem mulRightResidual_apply_eq_zero_iff (f : R →+ R) (X : R) :
    mulRightResidual f X = 0 ↔ f X = X * f 1 := by
  simp [sub_eq_zero]

/-- Forming the right-multiplication residual is equivariant with respect to unit conjugation
`PaperLib.AddEquiv.conjAddEndEquiv`. -/
theorem mulRightResidual_conjAddEndEquiv (u : Rˣ) (f : R →+ R) :
    mulRightResidual (AddEquiv.conjAddEndEquiv u f) =
      AddEquiv.conjAddEndEquiv u (mulRightResidual f) := by
  ext X
  simp [mul_sub, sub_mul, mul_assoc]

end Ring

/-! ### Inversion-power functional identity algebra -/

section Semiring

variable {R : Type*} [Semiring R]

/-- **Symmetry of the inversion-power identity**: if `f u = u ^ n * g u⁻¹` for all units `u : Rˣ`,
then `g u = u ^ n * f u⁻¹` for all units `u : Rˣ`. -/
theorem symm_of_apply_eq_pow_mul_inv {n : ℕ} {f g : R →+ R}
    (hfg : ∀ u : Rˣ, f u = (u : R) ^ n * g (u⁻¹ : Rˣ)) (u : Rˣ) :
    g u = (u : R) ^ n * f (u⁻¹ : Rˣ) := by
  have hpow : (u : R) ^ n * (u⁻¹ : Rˣ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      mul_inv_cancel, Units.val_one]
  have h := congrArg ((u : R) ^ n * ·) (hfg u⁻¹)
  rw [inv_inv, ← mul_assoc, hpow, one_mul] at h
  exact h.symm

/-- Equivalence form of symmetry for `∀ u : Rˣ, f u = (u : R) ^ n * g (u⁻¹ : Rˣ)`. -/
theorem apply_eq_pow_mul_inv_comm {n : ℕ} {f g : R →+ R} :
    (∀ u : Rˣ, f u = (u : R) ^ n * g (u⁻¹ : Rˣ)) ↔
      (∀ u : Rˣ, g u = (u : R) ^ n * f (u⁻¹ : Rˣ)) :=
  ⟨symm_of_apply_eq_pow_mul_inv, symm_of_apply_eq_pow_mul_inv⟩

/-- **Sum symmetrization**: if `f u = u ^ n * g u⁻¹` for all `u : Rˣ`, then the sum `f + g`
satisfies the single-map inversion-power identity `(f + g) u = u ^ n * (f + g) u⁻¹`. -/
theorem add_apply_eq_pow_mul_self_inv {n : ℕ} {f g : R →+ R}
    (hfg : ∀ u : Rˣ, f u = (u : R) ^ n * g (u⁻¹ : Rˣ)) (u : Rˣ) :
    (f + g) u = (u : R) ^ n * (f + g) (u⁻¹ : Rˣ) := by
  rw [_root_.AddMonoidHom.add_apply, hfg u, symm_of_apply_eq_pow_mul_inv hfg u,
    _root_.AddMonoidHom.add_apply, mul_add, add_comm]

/-- Right multiplication by any `c : R` satisfies the exponent-`2` inversion identity on units. -/
theorem mulRight_apply_eq_sq_mul_inv (c : R) (u : Rˣ) :
    _root_.AddMonoidHom.mulRight c u = (u : R) ^ 2 * _root_.AddMonoidHom.mulRight c (u⁻¹ : Rˣ) := by
  simp [sq, mul_assoc]

/-- Criterion for right multiplication by `c : R` to satisfy the exponent-`n` inversion identity
at a unit `u : Rˣ`. -/
theorem mulRight_apply_eq_pow_mul_inv_iff (c : R) (n : ℕ) (u : Rˣ) :
    _root_.AddMonoidHom.mulRight c u =
        (u : R) ^ n * _root_.AddMonoidHom.mulRight c (u⁻¹ : Rˣ) ↔
      (u : R) ^ 2 * c = (u : R) ^ n * c := by
  rw [← Units.mul_right_inj u]
  have h1 : (u : R) * _root_.AddMonoidHom.mulRight c u = (u : R) ^ 2 * c := by
    simp [sq, mul_assoc]
  have h2 :
      (u : R) * ((u : R) ^ n * _root_.AddMonoidHom.mulRight c (u⁻¹ : Rˣ)) = (u : R) ^ n * c := by
    rw [_root_.AddMonoidHom.mulRight_apply, ← mul_assoc, ← mul_assoc, ← pow_mul_comm', mul_assoc,
      mul_assoc, Units.mul_inv_cancel_left]
  rw [h1, h2]

/-- **Unit-conjugation transport of inversion-power identities**: if `f` and `g` satisfy
`f u = u ^ n * g u⁻¹` on all units `u : Rˣ`, then so do their unit conjugates
`PaperLib.AddEquiv.conjAddEndEquiv p f` and `PaperLib.AddEquiv.conjAddEndEquiv p g` for every
`p : Rˣ`. -/
theorem conjAddEndEquiv_apply_eq_pow_mul_inv {n : ℕ} {f g : R →+ R}
    (hfg : ∀ u : Rˣ, f u = (u : R) ^ n * g (u⁻¹ : Rˣ)) (p u : Rˣ) :
    AddEquiv.conjAddEndEquiv p f u =
      (u : R) ^ n * AddEquiv.conjAddEndEquiv p g (u⁻¹ : Rˣ) := by
  let v : Rˣ := p⁻¹ * u * p
  have hv_val : (v : R) = (p⁻¹ : Rˣ) * (u : R) * (p : R) := by
    simp [v]
  have hv_inv : (v⁻¹ : Rˣ) = p⁻¹ * u⁻¹ * p := by
    simp [v, mul_assoc]
  have hv_pow : ∀ k : ℕ, (v : R) ^ k = (p⁻¹ : Rˣ) * (u : R) ^ k * (p : R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hv_val]
      simp [mul_assoc]
  rw [AddEquiv.conjAddEndEquiv_apply, ← hv_val, hfg v, hv_pow n, hv_inv,
    AddEquiv.conjAddEndEquiv_apply]
  simp [mul_assoc]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- **Difference antisymmetrization**: if `f u = u ^ n * g u⁻¹` for all `u : Rˣ`, then the
difference `f - g` satisfies `(f - g) u + u ^ n * (f - g) u⁻¹ = 0`. -/
theorem sub_apply_add_pow_mul_self_inv {n : ℕ} {f g : R →+ R}
    (hfg : ∀ u : Rˣ, f u = (u : R) ^ n * g (u⁻¹ : Rˣ)) (u : Rˣ) :
    (f - g) u + (u : R) ^ n * (f - g) (u⁻¹ : Rˣ) = 0 := by
  rw [_root_.AddMonoidHom.sub_apply, _root_.AddMonoidHom.sub_apply, mul_sub,
    ← symm_of_apply_eq_pow_mul_inv hfg u, ← hfg u, sub_add_sub_cancel, sub_self]

/-- **Residual preservation at exponent `2`**: if `f u = u ^ 2 * f u⁻¹` for all `u : Rˣ`, then
its right-multiplication residual `mulRightResidual f` satisfies the same identity. -/
theorem mulRightResidual_apply_eq_sq_mul_inv {f : R →+ R}
    (hf : ∀ u : Rˣ, f u = (u : R) ^ 2 * f (u⁻¹ : Rˣ)) (u : Rˣ) :
    mulRightResidual f u = (u : R) ^ 2 * mulRightResidual f (u⁻¹ : Rˣ) := by
  rw [mulRightResidual_apply, mulRightResidual_apply, mul_sub, ← hf u]
  have h := mulRight_apply_eq_sq_mul_inv (f 1) u
  rw [_root_.AddMonoidHom.mulRight_apply, _root_.AddMonoidHom.mulRight_apply] at h
  rw [← h]

end Ring

end AddMonoidHom

/-! ### Non-involution witnesses and all-characteristic classification on division rings -/

namespace DivisionRing

/-- **Non-involution witness in a noncommutative division ring**: every noncommutative division
ring `D` (of arbitrary characteristic) contains a nonzero element `a` with `a ^ 2 ≠ 1`. -/
theorem exists_ne_zero_sq_ne_one_of_not_isMulCommutative {D : Type*} [DivisionRing D]
    (hnc : ¬ IsMulCommutative D) : ∃ a : D, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  have hpair : ∃ a b : D, a * b ≠ b * a := by
    by_contra h
    push Not at h
    exact hnc ⟨⟨h⟩⟩
  rcases hpair with ⟨a, b, hab⟩
  refine ⟨a, ?_, ?_⟩
  · rintro rfl
    exact hab (by simp)
  · intro hsq
    have hfac : (a - 1) * (a + 1) = 0 := by
      have : (a - 1) * (a + 1) = a ^ 2 - 1 := by
        rw [sq, sub_mul, mul_add, mul_add, one_mul, mul_one, mul_one, add_comm a 1,
          add_sub_add_right_eq_sub]
      rw [this, hsq, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have ha : a = 1 := sub_eq_zero.mp h1
      exact hab (by simp [ha])
    · have ha : a = -1 := eq_neg_of_add_eq_zero_left h2
      exact hab (by simp [ha])

/-- Sharpness of noncommutativity in `exists_ne_zero_sq_ne_one_of_not_isMulCommutative`:
every nonzero element of the commutative field `ZMod 3` satisfies `a ^ 2 = 1`. -/
theorem forall_sq_eq_one_of_ne_zero_zmod_three :
    ∀ a : ZMod 3, a ≠ 0 → a ^ 2 = 1 := by
  decide

/-- Sharpness of noncommutativity in `exists_ne_zero_sq_ne_one_of_not_isMulCommutative`:
every nonzero element of the commutative field `ZMod 2` satisfies `a ^ 2 = 1`. -/
theorem forall_sq_eq_one_of_ne_zero_zmod_two :
    ∀ a : ZMod 2, a ≠ 0 → a ^ 2 = 1 := by
  decide

/-- **Unconditional all-characteristic two-map equality**: on any noncommutative division ring $D$
(of arbitrary characteristic) and for any $n \in \mathbb{N}$, if $f, g : D \to+ D$ satisfy
$f(x) = x^n g(x^{-1})$ ($x \ne 0$), then $f = g$. -/
theorem eq_of_apply_eq_pow_mul_inv {D : Type*} [DivisionRing D] (hD : ¬ IsMulCommutative D)
    {n : ℕ} {f g : D →+ D} (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : f = g := by
  by_cases h2 : (2 : D) = 0
  · have := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact _root_.DivisionRing.eq_of_charP_two_of_apply_eq_pow_mul_inv hD hfg
  · exact _root_.DivisionRing.eq_of_two_ne_zero_of_apply_eq_pow_mul_inv h2 hD hfg

/-- **Unconditional all-characteristic single-map vanishing ($n \ne 2$)**: on any noncommutative
division ring $D$ and for any $n \ne 2$, every additive map $f : D \to+ D$ satisfying
$f(x) = x^n f(x^{-1})$ ($x \ne 0$) vanishes identically. -/
theorem eq_zero_of_apply_eq_pow_mul_self_inv {D : Type*} [DivisionRing D]
    (hD : ¬ IsMulCommutative D) {n : ℕ} (hn : n ≠ 2) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) : f = 0 := by
  by_cases h2 : (2 : D) = 0
  · have := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact _root_.DivisionRing.eq_zero_of_charP_two_of_apply_eq_pow_mul_self_inv hD hn hf
  · exact _root_.DivisionRing.eq_zero_of_two_ne_zero_of_apply_eq_pow_mul_self_inv h2 hD hn hf

/-- **Unconditional all-characteristic single-map linear form**: on any noncommutative division
ring $D$ and for any $n \in \mathbb{N}$, every additive map $f : D \to+ D$ satisfying
$f(x) = x^n f(x^{-1})$ ($x \ne 0$) satisfies $f(x) = x f(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_apply_eq_pow_mul_self_inv {D : Type*} [DivisionRing D]
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) (x : D) : f x = x * f 1 := by
  by_cases h2 : (2 : D) = 0
  · have := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact
      _root_.DivisionRing.apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_self_inv hD hf x
  · exact
      _root_.DivisionRing.apply_eq_mul_apply_one_of_two_ne_zero_of_apply_eq_pow_mul_self_inv
        h2 hD hf x

/-- **Unconditional all-characteristic two-map left vanishing ($n \ne 2$)**: on any noncommutative
division ring $D$, if $n \ne 2$ and $f, g : D \to+ D$ satisfy $f(x) = x^n g(x^{-1})$ for all
$x \ne 0$, then $f = 0$. -/
theorem eq_zero_of_apply_eq_pow_mul_inv_left {D : Type*} [DivisionRing D]
    (hD : ¬ IsMulCommutative D) {n : ℕ} (hn : n ≠ 2) {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : f = 0 := by
  have heq := eq_of_apply_eq_pow_mul_inv hD hfg
  subst heq
  exact eq_zero_of_apply_eq_pow_mul_self_inv hD hn hfg

/-- **Unconditional all-characteristic two-map right vanishing ($n \ne 2$)**: on any noncommutative
division ring $D$, if $n \ne 2$ and $f, g : D \to+ D$ satisfy $f(x) = x^n g(x^{-1})$ for all
$x \ne 0$, then $g = 0$. -/
theorem eq_zero_of_apply_eq_pow_mul_inv_right {D : Type*} [DivisionRing D]
    (hD : ¬ IsMulCommutative D) {n : ℕ} (hn : n ≠ 2) {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : g = 0 :=
  (eq_of_apply_eq_pow_mul_inv hD hfg).symm.trans
    (eq_zero_of_apply_eq_pow_mul_inv_left hD hn hfg)

/-- **Unconditional all-characteristic two-map left linear form**: on any noncommutative division
ring $D$, if $f, g : D \to+ D$ satisfy $f(x) = x^n g(x^{-1})$ for all $x \ne 0$, then
$f(x) = x f(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_apply_eq_pow_mul_inv_left {D : Type*} [DivisionRing D]
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) (x : D) : f x = x * f 1 := by
  have heq := eq_of_apply_eq_pow_mul_inv hD hfg
  subst heq
  exact apply_eq_mul_apply_one_of_apply_eq_pow_mul_self_inv hD hfg x

/-- **Unconditional all-characteristic two-map right linear form**: on any noncommutative division
ring $D$, if $f, g : D \to+ D$ satisfy $f(x) = x^n g(x^{-1})$ for all $x \ne 0$, then
$g(x) = x g(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_apply_eq_pow_mul_inv_right {D : Type*} [DivisionRing D]
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) (x : D) : g x = x * g 1 := by
  have heq := eq_of_apply_eq_pow_mul_inv hD hfg
  subst heq
  exact apply_eq_mul_apply_one_of_apply_eq_pow_mul_self_inv hD hfg x

end DivisionRing

/-! ### Non-vacuity witnesses on a nontrivial noncommutative matrix ring -/

private def swapMatInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0

private def swapMatIntUnit : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := swapMatInt
  inv := swapMatInt
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapMatInt, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapMatInt, Matrix.mul_apply, Fin.sum_univ_two]

private def e00MatInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0

private def e01MatInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0

namespace AddEquiv

/-- Non-vacuity witness on the nontrivial noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`: there
exist a unit `u` and an additive endomorphism `f` whose right-multiplication residual vanishes yet
whose unit conjugate `conjAddEndEquiv u f` is distinct from `f`. -/
theorem exists_conjAddEndEquiv_ne_and_mulRightResidual_eq_zero :
    ∃ (u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
      (f : Matrix (Fin 2) (Fin 2) ℤ →+ Matrix (Fin 2) (Fin 2) ℤ),
      conjAddEndEquiv u f ≠ f ∧ AddMonoidHom.mulRightResidual f = 0 := by
  refine ⟨swapMatIntUnit, _root_.AddMonoidHom.mulRight e00MatInt, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun g : Matrix (Fin 2) (Fin 2) ℤ →+ Matrix (Fin 2) (Fin 2) ℤ ↦ g 1 0 0) h
    simp [swapMatIntUnit, swapMatInt, e00MatInt, Matrix.mul_apply, Fin.sum_univ_two] at h1
  · rw [AddMonoidHom.mulRightResidual_eq_zero_iff]
    intro X
    simp

end AddEquiv

namespace AddMonoidHom

/-- Non-vacuity witness on the nontrivial noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`: left
multiplication by a non-central matrix has nonvanishing right-multiplication residual, and so does
its unit conjugate. -/
theorem exists_mulRightResidual_ne_zero :
    ∃ (u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
      (f : Matrix (Fin 2) (Fin 2) ℤ →+ Matrix (Fin 2) (Fin 2) ℤ),
      mulRightResidual f ≠ 0 ∧ mulRightResidual (AddEquiv.conjAddEndEquiv u f) ≠ 0 := by
  refine ⟨swapMatIntUnit, _root_.AddMonoidHom.mulLeft e00MatInt, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun g : Matrix (Fin 2) (Fin 2) ℤ →+ Matrix (Fin 2) (Fin 2) ℤ ↦
      g e01MatInt 0 1) h
    simp [e00MatInt, e01MatInt, Matrix.mul_apply] at h1
  · rw [mulRightResidual_conjAddEndEquiv]
    intro h
    have h0 : mulRightResidual (_root_.AddMonoidHom.mulLeft e00MatInt) = 0 := by
      simpa using congrArg (AddEquiv.conjAddEndEquiv swapMatIntUnit).symm h
    have h1 := congrArg (fun g : Matrix (Fin 2) (Fin 2) ℤ →+ Matrix (Fin 2) (Fin 2) ℤ ↦
      g e01MatInt 0 1) h0
    simp [e00MatInt, e01MatInt, Matrix.mul_apply] at h1

end AddMonoidHom

end PaperLib
