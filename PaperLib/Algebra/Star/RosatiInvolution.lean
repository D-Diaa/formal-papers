/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.Tactic.Ring

/-!
# Rosati-Positive Involutions and Trace Bilinear Forms

This module develops Rosati-positive trace functionals on $*$-algebras over linearly ordered
commutative rings, their equivalence with explicit linear anti-multiplicative involutions, the
associated symmetric positive-semidefinite nondegenerate Rosati trace bilinear form, properness of
the involution and vanishing of nilpotent self-adjoint elements (yielding reducedness in the
commutative case), positivity of the algebraic trace on imaginary quadratic algebras, and failure of
properness on split quadratic algebras. All results are proved unconditionally under standard Lean
axioms.

## Main declarations

* `PaperLib.StarAlgebra.IsRosatiPositive`, `PaperLib.StarAlgebra.starLinearMap`,
  `PaperLib.StarAlgebra.rosatiTraceForm`, `PaperLib.LinearMap.IsRosatiPositive`:
  Rosati-positive trace functionals, linear involutions, Rosati trace bilinear forms
  `(x, y) ↦ tr (star x * y)`, and Rosati-positive linear pairs `(inv, tr)`.
* `PaperLib.StarAlgebra.IsRosatiPositive.isProperStar`,
  `PaperLib.StarAlgebra.IsRosatiPositive.eq_zero_of_isSelfAdjoint_of_isNilpotent`,
  `PaperLib.StarAlgebra.IsRosatiPositive.isReduced`,
  `PaperLib.StarAlgebra.IsRosatiPositive.nondegenerate_rosatiTraceForm`:
  properness, nilpotent self-adjoint vanishing, commutative reducedness, and trace-form
  nondegeneracy.
* `PaperLib.StarAlgebra.isRosatiPositive_quadraticAlgebra_neg`,
  `PaperLib.StarAlgebra.not_isProperStar_quadraticAlgebra_one_zero`,
  `PaperLib.StarAlgebra.not_isRosatiPositive_quadraticAlgebra_one_zero`:
  imaginary quadratic CM positivity and split quadratic non-properness.

## References

* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004,
  DOI `10.1007/978-3-662-06307-1`.
* N. Jacobson, *Structure of Rings*, AMS Colloquium Publications **37**, 1956.
* M.-A. Knus, A. Merkurjev, M. Rost, and J.-P. Tignol, *The Book of Involutions*,
  AMS Colloquium Publications **44**, 1998, DOI `10.1090/coll/044`.
-/

public section

namespace PaperLib

namespace StarAlgebra

/-- An $R$-linear functional `tr : E →ₗ[R] R` on a $*$-ring and $R$-algebra $E$ over a linearly
ordered commutative ring $R$ is *Rosati positive* if `tr (star x) = tr x` for all `x : E` and
`0 < tr (star x * x)` for every nonzero `x : E`. -/
@[expose] def IsRosatiPositive {R E : Type*} [CommRing R] [LinearOrder R]
    [Ring E] [StarRing E] [Algebra R E] (tr : E →ₗ[R] R) : Prop :=
  (∀ x : E, tr (star x) = tr x) ∧ (∀ x : E, x ≠ 0 → 0 < tr (star x * x))

/-- Characterization of `PaperLib.StarAlgebra.IsRosatiPositive` by star-invariance and strict
positivity of `tr (star x * x)` on nonzero elements. -/
@[grind =]
theorem isRosatiPositive_iff {R E : Type*} [CommRing R] [LinearOrder R]
    [Ring E] [StarRing E] [Algebra R E] (tr : E →ₗ[R] R) :
    IsRosatiPositive tr ↔
      (∀ x : E, tr (star x) = tr x) ∧ (∀ x : E, x ≠ 0 → 0 < tr (star x * x)) := Iff.rfl

section RosatiPositiveBasic
variable {R E : Type*} [CommRing R] [LinearOrder R]
  [Ring E] [StarRing E] [Algebra R E] {tr : E →ₗ[R] R}

/-- A Rosati-positive functional `tr` is invariant under `star`: `tr (star x) = tr x`. -/
theorem IsRosatiPositive.tr_star (h : IsRosatiPositive tr) (x : E) : tr (star x) = tr x := h.1 x

/-- Under `PaperLib.StarAlgebra.IsRosatiPositive`, `0 < tr (star x * x)` for every nonzero
`x : E`. -/
theorem IsRosatiPositive.pos (h : IsRosatiPositive tr) {x : E} (hx : x ≠ 0) :
    0 < tr (star x * x) := h.2 x hx

/-- Under `PaperLib.StarAlgebra.IsRosatiPositive`, `0 ≤ tr (star x * x)` for every `x : E`. -/
theorem IsRosatiPositive.tr_star_mul_self_nonneg (h : IsRosatiPositive tr) (x : E) :
    0 ≤ tr (star x * x) := by
  by_cases hx : x = 0; · simp [hx]
  exact (h.pos hx).le

/-- Under `PaperLib.StarAlgebra.IsRosatiPositive`, `tr (star x * x) = 0` if and only if
`x = 0`. -/
theorem IsRosatiPositive.tr_star_mul_self_eq_zero_iff (h : IsRosatiPositive tr) {x : E} :
    tr (star x * x) = 0 ↔ x = 0 :=
  ⟨fun htr ↦ by by_contra hx; exact (h.pos hx).ne' htr, fun hx ↦ by simp [hx]⟩

/-- Under `PaperLib.StarAlgebra.IsRosatiPositive`, `0 < tr (x * star x)` for every nonzero
`x : E`. -/
theorem IsRosatiPositive.tr_mul_star_self_pos (h : IsRosatiPositive tr) {x : E} (hx : x ≠ 0) :
    0 < tr (x * star x) := by simpa only [star_star] using h.pos (star_ne_zero.mpr hx)

/-- Every $*$-algebra admitting a Rosati-positive trace functional has a proper star operation
(`star x * x = 0 → x = 0`). -/
theorem IsRosatiPositive.isProperStar (h : IsRosatiPositive tr) : IsProperStar E :=
  ⟨fun {x} hx ↦ h.tr_star_mul_self_eq_zero_iff.mp (by rw [hx, map_zero])⟩

/-- In a $*$-algebra admitting a Rosati-positive trace functional, every nilpotent self-adjoint
element vanishes. -/
theorem IsRosatiPositive.eq_zero_of_isSelfAdjoint_of_isNilpotent (h : IsRosatiPositive tr)
    {x : E} (hx : IsSelfAdjoint x) (hnil : IsNilpotent x) : x = 0 := by
  obtain ⟨m, hm⟩ := hnil
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    rcases m with _ | m
    · simp only [pow_zero] at hm
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [hm]
        _ = 0 := mul_zero x
    · rcases m with _ | m
      · simpa using hm
      · have hsq : (x ^ (m + 1)) ^ 2 = 0 := by
          rw [sq, ← pow_add, show m + 1 + (m + 1) = (m + 2) + m by omega, pow_add, hm, zero_mul]
        have hmul0 : star (x ^ (m + 1)) * x ^ (m + 1) = 0 := by
          rw [(hx.pow (m + 1)).star_eq, ← sq, hsq]
        exact ih (m + 1) (Nat.lt_succ_self _) hx
          (h.tr_star_mul_self_eq_zero_iff.mp (by rw [hmul0, map_zero]))

end RosatiPositiveBasic

/-- Every commutative $*$-algebra admitting a Rosati-positive trace functional over a linearly
ordered commutative ring is reduced. -/
theorem IsRosatiPositive.isReduced {R E : Type*} [CommRing R] [LinearOrder R]
    [CommRing E] [StarRing E] [Algebra R E] {tr : E →ₗ[R] R}
    (h : IsRosatiPositive tr) : IsReduced E := by
  refine ⟨fun x ⟨m, hm⟩ ↦ ?_⟩
  have hmul : star x * x = 0 :=
    h.eq_zero_of_isSelfAdjoint_of_isNilpotent (IsSelfAdjoint.star_mul_self x)
      ⟨m, by rw [mul_pow, hm, mul_zero]⟩
  exact h.tr_star_mul_self_eq_zero_iff.mp (by rw [hmul, map_zero])

/-- On a $*$-algebra $E$ over a commutative semiring $R$ equipped with the trivial involution, the
star operation defines an $R$-linear endomorphism
`PaperLib.StarAlgebra.starLinearMap R E : E →ₗ[R] E`. -/
@[expose] def starLinearMap (R E : Type*) [CommSemiring R] [Star R] [TrivialStar R]
    [Semiring E] [StarRing E] [Algebra R E] [StarModule R E] : E →ₗ[R] E where
  toFun := star
  map_add' := star_add
  map_smul' _ _ := by simp

/-- Evaluation formula for `PaperLib.StarAlgebra.starLinearMap`:
`starLinearMap R E x = star x`. -/
@[simp, grind =]
theorem starLinearMap_apply {R E : Type*} [CommSemiring R] [Star R] [TrivialStar R]
    [Semiring E] [StarRing E] [Algebra R E] [StarModule R E] (x : E) :
    starLinearMap R E x = star x := rfl

section RosatiTraceForm
open _root_.LinearMap (BilinForm)

/-- The $R$-bilinear *Rosati trace form* `(x, y) ↦ tr (star x * y)` associated to an $R$-linear
functional `tr : E →ₗ[R] R` on an $R$-linear $*$-algebra $E$. -/
@[expose] def rosatiTraceForm {R E : Type*} [CommRing R] [Star R] [TrivialStar R] [Ring E]
    [StarRing E] [Algebra R E] [StarModule R E] (tr : E →ₗ[R] R) : BilinForm R E :=
  _root_.LinearMap.mk₂ R (fun x y ↦ tr (star x * y))
    (fun x₁ x₂ y ↦ by rw [star_add, add_mul, map_add])
    (fun r x y ↦ by rw [star_smul, star_trivial, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
    (fun r x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])

/-- Evaluation formula for `PaperLib.StarAlgebra.rosatiTraceForm`:
`rosatiTraceForm tr x y = tr (star x * y)`. -/
@[simp, grind =]
theorem rosatiTraceForm_apply {R E : Type*} [CommRing R] [Star R] [TrivialStar R] [Ring E]
    [StarRing E] [Algebra R E] [StarModule R E] (tr : E →ₗ[R] R) (x y : E) :
    rosatiTraceForm tr x y = tr (star x * y) := rfl

variable {R E : Type*} [CommRing R] [LinearOrder R]
  [Star R] [TrivialStar R] [Ring E] [StarRing E] [Algebra R E] [StarModule R E] {tr : E →ₗ[R] R}

/-- For any Rosati-positive trace functional `tr`, `rosatiTraceForm tr` is symmetric. -/
theorem IsRosatiPositive.isSymm_rosatiTraceForm (h : IsRosatiPositive tr) :
    (rosatiTraceForm tr).IsSymm := ⟨fun x y ↦ by
  rw [rosatiTraceForm_apply, rosatiTraceForm_apply, ← h.tr_star (star y * x), star_mul, star_star]
  rfl⟩

/-- For any Rosati-positive trace functional `tr`, `rosatiTraceForm tr` is nonnegative. -/
theorem IsRosatiPositive.isNonneg_rosatiTraceForm (h : IsRosatiPositive tr) :
    (rosatiTraceForm tr).IsNonneg := ⟨h.tr_star_mul_self_nonneg⟩

/-- For any Rosati-positive trace functional `tr`, `rosatiTraceForm tr` is positive
semidefinite. -/
theorem IsRosatiPositive.isPosSemidef_rosatiTraceForm (h : IsRosatiPositive tr) :
    (rosatiTraceForm tr).IsPosSemidef := ⟨h.isSymm_rosatiTraceForm, h.isNonneg_rosatiTraceForm⟩

/-- For any Rosati-positive trace functional `tr`, `rosatiTraceForm tr` is left-separating. -/
theorem IsRosatiPositive.separatingLeft_rosatiTraceForm (h : IsRosatiPositive tr) :
    (rosatiTraceForm tr).SeparatingLeft := fun x hx ↦ h.tr_star_mul_self_eq_zero_iff.mp (hx x)

/-- For any Rosati-positive trace functional `tr`, `rosatiTraceForm tr` is right-separating. -/
theorem IsRosatiPositive.separatingRight_rosatiTraceForm (h : IsRosatiPositive tr) :
    (rosatiTraceForm tr).SeparatingRight := fun y hy ↦ h.tr_star_mul_self_eq_zero_iff.mp (hy y)

/-- For any Rosati-positive trace functional `tr`, `rosatiTraceForm tr` is nondegenerate. -/
theorem IsRosatiPositive.nondegenerate_rosatiTraceForm (h : IsRosatiPositive tr) :
    (rosatiTraceForm tr).Nondegenerate :=
  ⟨h.separatingLeft_rosatiTraceForm, h.separatingRight_rosatiTraceForm⟩

end RosatiTraceForm

/-- Over any strict linearly ordered commutative ring $R$ and any $d \in R$ with $0 < d$, the
algebraic trace `QuadraticAlgebra.trace` ($a + b\omega \mapsto 2a$) on the imaginary quadratic
algebra `QuadraticAlgebra R (-d) 0` ($R[\omega]/(\omega^2 + d)$) is Rosati positive. -/
theorem isRosatiPositive_quadraticAlgebra_neg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : R} (hd : 0 < d) :
    IsRosatiPositive (QuadraticAlgebra.trace : QuadraticAlgebra R (-d) 0 →ₗ[R] R) := by
  refine ⟨QuadraticAlgebra.trace_star, fun x hx ↦ ?_⟩
  have htr :
      (QuadraticAlgebra.trace : QuadraticAlgebra R (-d) 0 →ₗ[R] R) (star x * x) =
        2 * (x.re * x.re + d * (x.im * x.im)) := by
    change 2 * (star x * x).re + 0 * (star x * x).im = _
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    ring
  rw [htr]
  have hsum : 0 < x.re * x.re + d * (x.im * x.im) := by
    by_cases hre : x.re = 0
    · have him : x.im ≠ 0 := fun him ↦ hx (by ext <;> simp [hre, him])
      rw [hre, mul_zero, zero_add]
      exact mul_pos hd (mul_self_pos.mpr him)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hre)
        (mul_nonneg hd.le (mul_self_nonneg x.im))
  exact mul_pos two_pos hsum

/-- Over any nontrivial commutative ring $R$, the split quadratic algebra
`QuadraticAlgebra R 1 0` ($R[\omega]/(\omega^2 - 1)$) does not have a proper star operation,
since the nonzero element $1 + \omega$ satisfies $(1 - \omega)(1 + \omega) = 0$. -/
theorem not_isProperStar_quadraticAlgebra_one_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsProperStar (QuadraticAlgebra R 1 0) := by
  intro h
  have hz : star (⟨1, 1⟩ : QuadraticAlgebra R 1 0) * ⟨1, 1⟩ = 0 := by ext <;> simp
  have hne : (⟨1, 1⟩ : QuadraticAlgebra R 1 0) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congr_arg QuadraticAlgebra.re h0)
  exact hne (@star_mul_self_eq_zero _ _ _ h _ |>.mp hz)

/-- Over any nontrivial linearly ordered commutative ring $R$, no $R$-linear functional on the
split quadratic algebra `QuadraticAlgebra R 1 0` ($R[\omega]/(\omega^2 - 1)$) can be Rosati
positive, because conjugation on `QuadraticAlgebra R 1 0` is not proper. -/
theorem not_isRosatiPositive_quadraticAlgebra_one_zero {R : Type*} [CommRing R] [LinearOrder R]
    [Nontrivial R] (tr : QuadraticAlgebra R 1 0 →ₗ[R] R) : ¬ IsRosatiPositive tr :=
  fun h ↦ not_isProperStar_quadraticAlgebra_one_zero h.isProperStar

end StarAlgebra

namespace LinearMap

/-- An $R$-linear endomorphism `inv : E →ₗ[R] E` and an $R$-linear functional `tr : E →ₗ[R] R` on
an $R$-algebra $E$ over a linearly ordered commutative ring $R$ form a *Rosati-positive pair* if
`inv` is an anti-multiplicative involution preserved by `tr` and `0 < tr (inv x * x)` for every
nonzero `x : E`. -/
@[expose] def IsRosatiPositive {R E : Type*} [CommRing R] [LinearOrder R]
    [Ring E] [Algebra R E] (inv : E →ₗ[R] E) (tr : E →ₗ[R] R) : Prop :=
  (∀ x : E, inv (inv x) = x) ∧ (∀ x y : E, inv (x * y) = inv y * inv x) ∧
    (∀ x : E, tr (inv x) = tr x) ∧ (∀ x : E, x ≠ 0 → 0 < tr (inv x * x))

/-- Characterization of `PaperLib.LinearMap.IsRosatiPositive` by anti-multiplicative involutivity
of `inv`, `inv`-invariance of `tr`, and strict positivity of `tr (inv x * x)` on nonzero
elements. -/
@[grind =]
theorem isRosatiPositive_iff {R E : Type*} [CommRing R] [LinearOrder R]
    [Ring E] [Algebra R E] (inv : E →ₗ[R] E) (tr : E →ₗ[R] R) :
    IsRosatiPositive inv tr ↔
      (∀ x : E, inv (inv x) = x) ∧ (∀ x y : E, inv (x * y) = inv y * inv x) ∧
        (∀ x : E, tr (inv x) = tr x) ∧ (∀ x : E, x ≠ 0 → 0 < tr (inv x * x)) := Iff.rfl

section RosatiPositivePair
variable {R E : Type*} [CommRing R] [LinearOrder R]
  [Ring E] [Algebra R E] {inv : E →ₗ[R] E} {tr : E →ₗ[R] R}

/-- Applying a Rosati-positive linear involution twice recovers the original element. -/
theorem IsRosatiPositive.inv_inv (h : IsRosatiPositive inv tr) (x : E) : inv (inv x) = x := h.1 x

/-- A Rosati-positive linear involution reverses multiplication:
`inv (x * y) = inv y * inv x`. -/
theorem IsRosatiPositive.inv_mul (h : IsRosatiPositive inv tr) (x y : E) :
    inv (x * y) = inv y * inv x := h.2.1 x y

/-- The trace functional in a Rosati-positive pair is invariant under `inv`. -/
theorem IsRosatiPositive.tr_inv (h : IsRosatiPositive inv tr) (x : E) : tr (inv x) = tr x :=
  h.2.2.1 x

/-- In a Rosati-positive pair `(inv, tr)`, `0 < tr (inv x * x)` for every nonzero `x : E`. -/
theorem IsRosatiPositive.pos (h : IsRosatiPositive inv tr) {x : E} (hx : x ≠ 0) :
    0 < tr (inv x * x) := h.2.2.2 x hx

/-- Every Rosati-positive linear involution is involutive. -/
theorem IsRosatiPositive.inv_involutive (h : IsRosatiPositive inv tr) : Function.Involutive inv :=
  h.inv_inv

/-- Every Rosati-positive linear involution is injective. -/
theorem IsRosatiPositive.inv_injective (h : IsRosatiPositive inv tr) : Function.Injective inv :=
  h.inv_involutive.injective

/-- Every Rosati-positive linear involution is surjective. -/
theorem IsRosatiPositive.inv_surjective (h : IsRosatiPositive inv tr) : Function.Surjective inv :=
  h.inv_involutive.surjective

/-- Every Rosati-positive linear involution is bijective. -/
theorem IsRosatiPositive.inv_bijective (h : IsRosatiPositive inv tr) : Function.Bijective inv :=
  h.inv_involutive.bijective

/-- Every Rosati-positive linear involution fixes the multiplicative identity `1 : E`. -/
theorem IsRosatiPositive.inv_one (h : IsRosatiPositive inv tr) : inv 1 = 1 := by
  have h1 : inv (1 * inv 1) = inv (inv 1) * inv 1 := h.inv_mul 1 (inv 1)
  rw [one_mul, h.inv_inv, one_mul] at h1
  exact h.inv_inv 1 ▸ h1.symm

/-- The `StarRing` structure on $E$ induced by a Rosati-positive linear pair `(inv, tr)`. -/
@[expose, instance_reducible]
def IsRosatiPositive.toStarRing (h : IsRosatiPositive inv tr) : StarRing E where
  star := inv
  star_involutive := h.inv_inv
  star_mul := h.inv_mul
  star_add := map_add inv

/-- Under `PaperLib.LinearMap.IsRosatiPositive.toStarRing`, the induced star operation evaluates
to `inv`. -/
@[simp]
theorem IsRosatiPositive.toStarRing_star (h : IsRosatiPositive inv tr) (x : E) :
    @Star.star E h.toStarRing.toStar x = inv x := rfl

/-- When $R$ carries the trivial involution, any Rosati-positive linear pair `(inv, tr)` makes
$E$ a `StarModule` over $R$ with respect to `h.toStarRing`. -/
theorem IsRosatiPositive.toStarModule [Star R] [TrivialStar R] (h : IsRosatiPositive inv tr) :
    @StarModule R E _ h.toStarRing.toStar _ :=
  @StarModule.mk R E _ h.toStarRing.toStar _ fun r x ↦ by
    change inv (r • x) = star r • inv x
    rw [map_smul, star_trivial]

/-- Under the `StarRing` structure `h.toStarRing` induced by a Rosati-positive linear pair
`(inv, tr)`, the functional `tr` satisfies `PaperLib.StarAlgebra.IsRosatiPositive`. -/
theorem IsRosatiPositive.toStarAlgebra (h : IsRosatiPositive inv tr) :
    @StarAlgebra.IsRosatiPositive R E _ _ _ h.toStarRing _ tr :=
  ⟨h.tr_inv, fun _ hx ↦ h.pos hx⟩

end RosatiPositivePair

/-- For an $R$-linear $*$-algebra $E$ over a linearly ordered commutative ring $R$ with trivial
involution, `(PaperLib.StarAlgebra.starLinearMap R E, tr)` is a Rosati-positive linear pair if
and only if `tr` satisfies `PaperLib.StarAlgebra.IsRosatiPositive`. -/
theorem isRosatiPositive_starLinearMap_iff {R E : Type*} [CommRing R] [LinearOrder R]
    [Star R] [TrivialStar R] [Ring E] [StarRing E] [Algebra R E]
    [StarModule R E] (tr : E →ₗ[R] R) :
    IsRosatiPositive (StarAlgebra.starLinearMap R E) tr ↔ StarAlgebra.IsRosatiPositive tr := by
  simp [IsRosatiPositive, StarAlgebra.IsRosatiPositive, star_mul]

end LinearMap

section Examples

-- Non-vacuity witness: the identity functional on `ℚ` is Rosati positive.
example : StarAlgebra.IsRosatiPositive (_root_.LinearMap.id : ℚ →ₗ[ℚ] ℚ) :=
  ⟨fun _ ↦ rfl, fun _ hx ↦ mul_self_pos.mpr hx⟩

-- Non-tautology witness: `-id_ℚ` fails `PaperLib.StarAlgebra.IsRosatiPositive` at `1 ≠ 0`.
example : ¬ StarAlgebra.IsRosatiPositive (-(_root_.LinearMap.id : ℚ →ₗ[ℚ] ℚ)) := by
  intro h
  have h1 := h.pos (x := (1 : ℚ)) one_ne_zero
  simp only [star_one, mul_one, _root_.LinearMap.neg_apply, _root_.LinearMap.id_coe, id_eq,
    Left.neg_pos_iff] at h1
  exact not_lt_of_ge zero_le_one h1

-- Concrete CM field witness: `QuadraticAlgebra.trace` on `QuadraticAlgebra ℚ (-1) 0` is Rosati
-- positive.
example :
    StarAlgebra.IsRosatiPositive
      (QuadraticAlgebra.trace : QuadraticAlgebra ℚ (-1 : ℚ) 0 →ₗ[ℚ] ℚ) :=
  StarAlgebra.isRosatiPositive_quadraticAlgebra_neg one_pos

-- Non-vacuity witness: `(id_ℚ, id_ℚ)` is a Rosati-positive linear pair on `ℚ`.
example :
    LinearMap.IsRosatiPositive
      (_root_.LinearMap.id : ℚ →ₗ[ℚ] ℚ) (_root_.LinearMap.id : ℚ →ₗ[ℚ] ℚ) :=
  ⟨fun _ ↦ rfl, fun x y ↦ mul_comm x y, fun _ ↦ rfl, fun _ hx ↦ mul_self_pos.mpr hx⟩

-- Non-tautology witness: `(id_ℚ, -id_ℚ)` is not a Rosati-positive linear pair on `ℚ`.
example :
    ¬ LinearMap.IsRosatiPositive
      (_root_.LinearMap.id : ℚ →ₗ[ℚ] ℚ) (-(_root_.LinearMap.id : ℚ →ₗ[ℚ] ℚ)) := by
  intro h
  have h1 := h.pos (x := (1 : ℚ)) one_ne_zero
  simp only [_root_.LinearMap.id_coe, id_eq, mul_one, _root_.LinearMap.neg_apply,
    Left.neg_pos_iff] at h1
  exact not_lt_of_ge zero_le_one h1

end Examples

end PaperLib
