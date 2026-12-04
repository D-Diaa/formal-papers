module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Ahlfors Adjugate and Pseudo-Determinant for $2 \times 2$ Matrices over Rings with Anti-Involution

Given an associative unital ring `A` and a ring anti-endomorphism `τ : A →+* Aᵐᵒᵖ`, this module
develops the $2 \times 2$ Ahlfors adjugate `PaperLib.Matrix.ahlforsAdjugate τ M` and Ahlfors
pseudo-determinant `PaperLib.Matrix.ahlforsPseudoDet τ M` underlying Ahlfors-type Clifford and
noncommutative Möbius matrix calculus:

1. **Core operations (`PaperLib.Matrix.ahlforsAdjugate`, `PaperLib.Matrix.ahlforsPseudoDet`)**:
   entrywise formulas, diagonal and triangular specializations, additive compatibility, and
   unconditional reversal of matrix products
   `ahlforsAdjugate τ (M * N) = ahlforsAdjugate τ N * ahlforsAdjugate τ M`.
2. **Involutive anti-automorphism and commutative bridge**: when `τ` is involutive
   (`∀ x, (τ (τ x).unop).unop = x`), `ahlforsAdjugate τ` is involutive and upgrades to a ring
   isomorphism `PaperLib.Matrix.ahlforsAdjugateRingEquiv` onto `(Matrix (Fin 2) (Fin 2) A)ᵐᵒᵖ`;
   over a commutative ring `R` with `(RingEquiv.toOpposite R).toRingHom`, `ahlforsAdjugate` and
   `ahlforsPseudoDet` recover `Matrix.adjugate` and `Matrix.det`.
3. **Matrix-adjugate products, scalar criterion, multiplicativity, and units**: explicit entries of
   `M * ahlforsAdjugate τ M` and `ahlforsAdjugate τ M * M`, exact `iff` characterizations of when
   either product lies in the image of `algebraMap R (Matrix (Fin 2) (Fin 2) A)` in terms of the
   pseudo-determinant and off-diagonal `τ`-symmetry, multiplicative closure of scalar-adjugate
   matrices, multiplicativity of `ahlforsPseudoDet` on that locus, and constructive units
   `PaperLib.Matrix.unitOfAhlforsAdjugate` with explicit `Ring.inverse` formula.
4. **Noncommutative separation and nontrivial witnesses**: using `PaperLib.Matrix.transposeAntiHom`
   on `Matrix (Fin 2) (Fin 2) ℤ`, explicit $2 \times 2$ block matrices show that `ahlforsPseudoDet`
   is not globally multiplicative without off-diagonal symmetry, while genuinely non-scalar,
   non-identity block matrices satisfy both two-sided scalar adjugate identities with scalar `2`.

## Main declarations

* `PaperLib.Matrix.ahlforsAdjugate`: the $2 \times 2$ τ-adjugate matrix
  `Matrix.of ![![(τ (M 1 1)).unop, -(τ (M 0 1)).unop], ![-(τ (M 1 0)).unop, (τ (M 0 0)).unop]]`.
* `PaperLib.Matrix.ahlforsPseudoDet`: the Ahlfors pseudo-determinant
  `M 0 0 * (τ (M 1 1)).unop - M 0 1 * (τ (M 1 0)).unop`.
* `PaperLib.Matrix.ahlforsAdjugate_mul`, `PaperLib.Matrix.ahlforsAdjugateRingHom`: unconditional
  product reversal and bundled opposite-ring homomorphism for `PaperLib.Matrix.ahlforsAdjugate`.
* `PaperLib.Matrix.ahlforsAdjugateRingEquiv`: ring isomorphism
  `Matrix (Fin 2) (Fin 2) A ≃+* (Matrix (Fin 2) (Fin 2) A)ᵐᵒᵖ` when `τ` is involutive.
* `PaperLib.Matrix.ahlforsAdjugate_toOpposite_eq_adjugate`,
  `PaperLib.Matrix.ahlforsPseudoDet_toOpposite_eq_det`: commutative specialization recovering
  `Matrix.adjugate` and `Matrix.det`.
* `PaperLib.Matrix.mul_ahlforsAdjugate_eq_algebraMap_iff`,
  `PaperLib.Matrix.ahlforsAdjugate_mul_self_eq_algebraMap_iff`: scalar product characterizations
  via the pseudo-determinant and off-diagonal `τ`-symmetry.
* `PaperLib.Matrix.mul_ahlforsAdjugate_mul`, `PaperLib.Matrix.ahlforsAdjugate_mul_self_mul`,
  `PaperLib.Matrix.ahlforsPseudoDet_mul_of_mul_ahlforsAdjugate`: multiplicative closure and
  pseudo-determinant multiplicativity on scalar-adjugate matrices.
* `PaperLib.Matrix.unitOfAhlforsAdjugate`,
  `PaperLib.Matrix.isUnit_of_mul_ahlforsAdjugate_eq_algebraMap`,
  `PaperLib.Matrix.ringInverse_of_mul_ahlforsAdjugate_eq_algebraMap`: constructive invertibility
  and `Ring.inverse` formula when `r` is a unit in `R`.
* `PaperLib.Matrix.transposeAntiHom`, `PaperLib.Matrix.exists_ahlforsPseudoDet_mul_ne`,
  `PaperLib.Matrix.exists_nonscalar_mul_ahlforsAdjugate_eq_two`: noncommutative separation and
  nontrivial positive witness over `Matrix (Fin 2) (Fin 2) ℤ`.

## References

* L. V. Ahlfors, *Möbius Transformations in Several Dimensions*, Ordway Professorship Lectures in
  Mathematics, University of Minnesota, Minneapolis, MN, 1981.
* L. V. Ahlfors, *Old and new in Möbius groups*, Ann. Acad. Sci. Fenn. Ser. A I Math. 9 (1984),
  93–105, doi:10.5186/aasfm.1984.0901.
* J. Elstrodt, F. Grunewald, and J. Mennicke, *Vahlen's group of Clifford matrices and
  spin-groups*, Math. Z. 196 (1987), 369–390, doi:10.1007/bf01200359.
* J. E. Gilbert and M. A. M. Murray, *Clifford Algebras and Dirac Operators in Harmonic Analysis*,
  Cambridge Studies in Advanced Mathematics 26, Cambridge University Press, Cambridge, 1991,
  doi:10.1017/cbo9780511611582.
* P. L. Waterman, *Möbius Transformations in Several Dimensions*, Adv. Math. 101 (1993), 87–113,
  doi:10.1006/aima.1993.1043.
* P. Lounesto, *Clifford Algebras and Spinors*, 2nd ed., London Mathematical Society Lecture Note
  Series 286, Cambridge University Press, Cambridge, 2001, doi:10.1017/cbo9780511526022.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section Ring

variable {A : Type*} [Ring A]

/-- The $2 \times 2$ Ahlfors adjugate of `M` with respect to a ring anti-endomorphism
`τ : A →+* Aᵐᵒᵖ`, swapping the diagonal entries, negating the off-diagonal entries, and applying
`x ↦ (τ x).unop` entrywise. -/
def ahlforsAdjugate (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) A :=
  _root_.Matrix.of
    ![![(τ (M 1 1)).unop, -(τ (M 0 1)).unop], ![-(τ (M 1 0)).unop, (τ (M 0 0)).unop]]

/-- Explicit matrix formula defining `PaperLib.Matrix.ahlforsAdjugate`. -/
theorem ahlforsAdjugate_def (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ M =
      _root_.Matrix.of ![![(τ (M 1 1)).unop, -(τ (M 0 1)).unop],
        ![-(τ (M 1 0)).unop, (τ (M 0 0)).unop]] :=
  by rfl

/-- The `(0, 0)` entry of `ahlforsAdjugate τ M` is `(τ (M 1 1)).unop`. -/
@[simp, grind =]
theorem ahlforsAdjugate_apply_zero_zero (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ M 0 0 = (τ (M 1 1)).unop :=
  by rfl

/-- The `(0, 1)` entry of `ahlforsAdjugate τ M` is `-(τ (M 0 1)).unop`. -/
@[simp, grind =]
theorem ahlforsAdjugate_apply_zero_one (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ M 0 1 = -(τ (M 0 1)).unop :=
  by rfl

/-- The `(1, 0)` entry of `ahlforsAdjugate τ M` is `-(τ (M 1 0)).unop`. -/
@[simp, grind =]
theorem ahlforsAdjugate_apply_one_zero (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ M 1 0 = -(τ (M 1 0)).unop :=
  by rfl

/-- The `(1, 1)` entry of `ahlforsAdjugate τ M` is `(τ (M 0 0)).unop`. -/
@[simp, grind =]
theorem ahlforsAdjugate_apply_one_one (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ M 1 1 = (τ (M 0 0)).unop :=
  by rfl

/-- The Ahlfors pseudo-determinant `M 0 0 * (τ (M 1 1)).unop - M 0 1 * (τ (M 1 0)).unop` of a
$2 \times 2$ matrix `M` with respect to a ring anti-endomorphism `τ : A →+* Aᵐᵒᵖ`. -/
def ahlforsPseudoDet (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) : A :=
  M 0 0 * (τ (M 1 1)).unop - M 0 1 * (τ (M 1 0)).unop

/-- Explicit formula defining `PaperLib.Matrix.ahlforsPseudoDet`. -/
theorem ahlforsPseudoDet_def (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsPseudoDet τ M = M 0 0 * (τ (M 1 1)).unop - M 0 1 * (τ (M 1 0)).unop :=
  by rfl

/-- The Ahlfors pseudo-determinant of the zero $2 \times 2$ matrix is `0`. -/
@[simp, grind =]
theorem ahlforsPseudoDet_zero (τ : A →+* Aᵐᵒᵖ) :
    ahlforsPseudoDet τ (0 : Matrix (Fin 2) (Fin 2) A) = 0 := by
  simp [ahlforsPseudoDet_def]

/-- The Ahlfors pseudo-determinant of the identity $2 \times 2$ matrix is `1`. -/
@[simp, grind =]
theorem ahlforsPseudoDet_one (τ : A →+* Aᵐᵒᵖ) :
    ahlforsPseudoDet τ (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  simp [ahlforsPseudoDet_def]

/-- On a diagonal $2 \times 2$ matrix `diagonal d`, `PaperLib.Matrix.ahlforsAdjugate τ` swaps the
two diagonal entries and applies `x ↦ (τ x).unop`. -/
theorem ahlforsAdjugate_diagonal (τ : A →+* Aᵐᵒᵖ) (d : Fin 2 → A) :
    ahlforsAdjugate τ (diagonal d) = diagonal ![(τ (d 1)).unop, (τ (d 0)).unop] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For a diagonal $2 \times 2$ matrix `diagonal d`, the Ahlfors pseudo-determinant equals
`d 0 * (τ (d 1)).unop`. -/
@[simp, grind =]
theorem ahlforsPseudoDet_diagonal (τ : A →+* Aᵐᵒᵖ) (d : Fin 2 → A) :
    ahlforsPseudoDet τ (diagonal d) = d 0 * (τ (d 1)).unop := by
  simp [ahlforsPseudoDet_def]

/-- For an upper-triangular $2 \times 2$ matrix (`M 1 0 = 0`), the Ahlfors pseudo-determinant
reduces to `M 0 0 * (τ (M 1 1)).unop`. -/
theorem ahlforsPseudoDet_of_lowerLeft_eq_zero (τ : A →+* Aᵐᵒᵖ) {M : Matrix (Fin 2) (Fin 2) A}
    (hM : M 1 0 = 0) :
    ahlforsPseudoDet τ M = M 0 0 * (τ (M 1 1)).unop := by
  simp [ahlforsPseudoDet_def, hM]

/-- For a lower-triangular $2 \times 2$ matrix (`M 0 1 = 0`), the Ahlfors pseudo-determinant
reduces to `M 0 0 * (τ (M 1 1)).unop`. -/
theorem ahlforsPseudoDet_of_upperRight_eq_zero (τ : A →+* Aᵐᵒᵖ) {M : Matrix (Fin 2) (Fin 2) A}
    (hM : M 0 1 = 0) :
    ahlforsPseudoDet τ M = M 0 0 * (τ (M 1 1)).unop := by
  simp [ahlforsPseudoDet_def, hM]

/-- The Ahlfors adjugate of the zero $2 \times 2$ matrix is `0`. -/
@[simp, grind =]
theorem ahlforsAdjugate_zero (τ : A →+* Aᵐᵒᵖ) :
    ahlforsAdjugate τ (0 : Matrix (Fin 2) (Fin 2) A) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Ahlfors adjugate of the identity $2 \times 2$ matrix is `1`. -/
@[simp, grind =]
theorem ahlforsAdjugate_one (τ : A →+* Aᵐᵒᵖ) :
    ahlforsAdjugate τ (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `PaperLib.Matrix.ahlforsAdjugate` preserves matrix addition. -/
theorem ahlforsAdjugate_add (τ : A →+* Aᵐᵒᵖ) (M N : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ (M + N) = ahlforsAdjugate τ M + ahlforsAdjugate τ N := by
  ext i j
  rw [_root_.Matrix.add_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, _root_.Matrix.add_apply,
      ahlforsAdjugate_apply_zero_zero, ahlforsAdjugate_apply_zero_one,
      ahlforsAdjugate_apply_one_zero, ahlforsAdjugate_apply_one_one, map_add, MulOpposite.unop_add,
      neg_add_rev] <;>
    abel

/-- `PaperLib.Matrix.ahlforsAdjugate` commutes with matrix negation. -/
theorem ahlforsAdjugate_neg (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ (-M) = -ahlforsAdjugate τ M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `PaperLib.Matrix.ahlforsAdjugate` preserves matrix subtraction. -/
theorem ahlforsAdjugate_sub (τ : A →+* Aᵐᵒᵖ) (M N : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ (M - N) = ahlforsAdjugate τ M - ahlforsAdjugate τ N := by
  rw [sub_eq_add_neg, ahlforsAdjugate_add, ahlforsAdjugate_neg, ← sub_eq_add_neg]

/-- For every ring anti-endomorphism `τ : A →+* Aᵐᵒᵖ` (without any involutivity assumption),
`PaperLib.Matrix.ahlforsAdjugate τ` reverses $2 \times 2$ matrix multiplication. -/
theorem ahlforsAdjugate_mul (τ : A →+* Aᵐᵒᵖ) (M N : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ (M * N) = ahlforsAdjugate τ N * ahlforsAdjugate τ M := by
  ext i j
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, _root_.Matrix.mul_apply, Fin.sum_univ_two,
      ahlforsAdjugate_apply_zero_zero, ahlforsAdjugate_apply_zero_one,
      ahlforsAdjugate_apply_one_zero, ahlforsAdjugate_apply_one_one, map_add, map_mul,
      MulOpposite.unop_add, MulOpposite.unop_mul, neg_add_rev, mul_neg, neg_mul, neg_neg] <;>
    abel

/-- For every ring anti-endomorphism `τ : A →+* Aᵐᵒᵖ`, `M ↦ MulOpposite.op (ahlforsAdjugate τ M)`
is a unital ring homomorphism from `Matrix (Fin 2) (Fin 2) A` to `(Matrix (Fin 2) (Fin 2) A)ᵐᵒᵖ`. -/
def ahlforsAdjugateRingHom (τ : A →+* Aᵐᵒᵖ) :
    Matrix (Fin 2) (Fin 2) A →+* (Matrix (Fin 2) (Fin 2) A)ᵐᵒᵖ where
  toFun M := MulOpposite.op (ahlforsAdjugate τ M)
  map_one' := by rw [ahlforsAdjugate_one, MulOpposite.op_one]
  map_mul' M N := by rw [ahlforsAdjugate_mul, MulOpposite.op_mul]
  map_zero' := by rw [ahlforsAdjugate_zero, MulOpposite.op_zero]
  map_add' M N := by rw [ahlforsAdjugate_add, MulOpposite.op_add]

/-- Explicit ring-homomorphism structure defining `PaperLib.Matrix.ahlforsAdjugateRingHom`. -/
theorem ahlforsAdjugateRingHom_def (τ : A →+* Aᵐᵒᵖ) :
    ahlforsAdjugateRingHom τ =
      { toFun := fun M ↦ MulOpposite.op (ahlforsAdjugate τ M)
        map_one' := by rw [ahlforsAdjugate_one, MulOpposite.op_one]
        map_mul' := fun M N ↦ by rw [ahlforsAdjugate_mul, MulOpposite.op_mul]
        map_zero' := by rw [ahlforsAdjugate_zero, MulOpposite.op_zero]
        map_add' := fun M N ↦ by rw [ahlforsAdjugate_add, MulOpposite.op_add] } :=
  by rfl

/-- Applying `ahlforsAdjugateRingHom τ` to `M` yields `MulOpposite.op (ahlforsAdjugate τ M)`. -/
@[simp, grind =]
theorem ahlforsAdjugateRingHom_apply (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugateRingHom τ M = MulOpposite.op (ahlforsAdjugate τ M) :=
  by rfl

/-- When `τ` is involutive (`∀ x, (τ (τ x).unop).unop = x`), applying
`PaperLib.Matrix.ahlforsAdjugate τ` twice returns the original matrix. -/
@[simp, grind =]
theorem ahlforsAdjugate_ahlforsAdjugate {τ : A →+* Aᵐᵒᵖ} (hτ : ∀ x : A, (τ (τ x).unop).unop = x)
    (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ (ahlforsAdjugate τ M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hτ]

/-- When `τ` is involutive, `PaperLib.Matrix.ahlforsAdjugate τ` is injective. -/
theorem ahlforsAdjugate_injective {τ : A →+* Aᵐᵒᵖ} (hτ : ∀ x : A, (τ (τ x).unop).unop = x) :
    Function.Injective (ahlforsAdjugate τ) :=
  Function.Involutive.injective (ahlforsAdjugate_ahlforsAdjugate hτ)

/-- When `τ` is involutive, `PaperLib.Matrix.ahlforsAdjugate τ` is bijective. -/
theorem ahlforsAdjugate_bijective {τ : A →+* Aᵐᵒᵖ} (hτ : ∀ x : A, (τ (τ x).unop).unop = x) :
    Function.Bijective (ahlforsAdjugate τ) :=
  Function.Involutive.bijective (ahlforsAdjugate_ahlforsAdjugate hτ)

/-- When `τ` is involutive, `PaperLib.Matrix.ahlforsAdjugate τ` induces a ring isomorphism from
`Matrix (Fin 2) (Fin 2) A` onto its multiplicative opposite `(Matrix (Fin 2) (Fin 2) A)ᵐᵒᵖ`. -/
def ahlforsAdjugateRingEquiv (τ : A →+* Aᵐᵒᵖ) (hτ : ∀ x : A, (τ (τ x).unop).unop = x) :
    Matrix (Fin 2) (Fin 2) A ≃+* (Matrix (Fin 2) (Fin 2) A)ᵐᵒᵖ where
  toFun M := MulOpposite.op (ahlforsAdjugate τ M)
  invFun x := ahlforsAdjugate τ x.unop
  left_inv M := ahlforsAdjugate_ahlforsAdjugate hτ M
  right_inv x := MulOpposite.unop_injective (ahlforsAdjugate_ahlforsAdjugate hτ x.unop)
  map_mul' M N := by rw [ahlforsAdjugate_mul, MulOpposite.op_mul]
  map_add' M N := by rw [ahlforsAdjugate_add, MulOpposite.op_add]

/-- Forward application formula for `PaperLib.Matrix.ahlforsAdjugateRingEquiv`. -/
@[simp, grind =]
theorem ahlforsAdjugateRingEquiv_apply (τ : A →+* Aᵐᵒᵖ) (hτ : ∀ x : A, (τ (τ x).unop).unop = x)
    (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugateRingEquiv τ hτ M = MulOpposite.op (ahlforsAdjugate τ M) :=
  by rfl

/-- Inverse application formula for `PaperLib.Matrix.ahlforsAdjugateRingEquiv`. -/
@[simp, grind =]
theorem ahlforsAdjugateRingEquiv_symm_apply (τ : A →+* Aᵐᵒᵖ)
    (hτ : ∀ x : A, (τ (τ x).unop).unop = x) (x : (Matrix (Fin 2) (Fin 2) A)ᵐᵒᵖ) :
    (ahlforsAdjugateRingEquiv τ hτ).symm x = ahlforsAdjugate τ x.unop :=
  by rfl

/-- The `(0, 0)` entry of `M * ahlforsAdjugate τ M` is `ahlforsPseudoDet τ M`. -/
@[simp, grind =]
theorem mul_ahlforsAdjugate_apply_zero_zero (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    (M * ahlforsAdjugate τ M) 0 0 = ahlforsPseudoDet τ M := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  simp [ahlforsPseudoDet_def, sub_eq_add_neg]

/-- The `(0, 1)` entry of `M * ahlforsAdjugate τ M` is
`M 0 1 * (τ (M 0 0)).unop - M 0 0 * (τ (M 0 1)).unop`. -/
@[simp, grind =]
theorem mul_ahlforsAdjugate_apply_zero_one (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    (M * ahlforsAdjugate τ M) 0 1 = M 0 1 * (τ (M 0 0)).unop - M 0 0 * (τ (M 0 1)).unop := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, ahlforsAdjugate_apply_zero_one, ahlforsAdjugate_apply_one_one, mul_neg,
    sub_eq_add_neg]
  abel

/-- The `(1, 0)` entry of `M * ahlforsAdjugate τ M` is
`M 1 0 * (τ (M 1 1)).unop - M 1 1 * (τ (M 1 0)).unop`. -/
@[simp, grind =]
theorem mul_ahlforsAdjugate_apply_one_zero (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    (M * ahlforsAdjugate τ M) 1 0 = M 1 0 * (τ (M 1 1)).unop - M 1 1 * (τ (M 1 0)).unop := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The `(1, 1)` entry of `M * ahlforsAdjugate τ M` is
`M 1 1 * (τ (M 0 0)).unop - M 1 0 * (τ (M 0 1)).unop`. -/
@[simp, grind =]
theorem mul_ahlforsAdjugate_apply_one_one (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    (M * ahlforsAdjugate τ M) 1 1 = M 1 1 * (τ (M 0 0)).unop - M 1 0 * (τ (M 0 1)).unop := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, ahlforsAdjugate_apply_zero_one, ahlforsAdjugate_apply_one_one, mul_neg,
    sub_eq_add_neg]
  abel

/-- The `(0, 0)` entry of `ahlforsAdjugate τ M * M` is
`(τ (M 1 1)).unop * M 0 0 - (τ (M 0 1)).unop * M 1 0`. -/
@[simp, grind =]
theorem ahlforsAdjugate_mul_self_apply_zero_zero (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    (ahlforsAdjugate τ M * M) 0 0 = (τ (M 1 1)).unop * M 0 0 - (τ (M 0 1)).unop * M 1 0 := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The `(0, 1)` entry of `ahlforsAdjugate τ M * M` is
`(τ (M 1 1)).unop * M 0 1 - (τ (M 0 1)).unop * M 1 1`. -/
@[simp, grind =]
theorem ahlforsAdjugate_mul_self_apply_zero_one (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    (ahlforsAdjugate τ M * M) 0 1 = (τ (M 1 1)).unop * M 0 1 - (τ (M 0 1)).unop * M 1 1 := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The `(1, 0)` entry of `ahlforsAdjugate τ M * M` is
`(τ (M 0 0)).unop * M 1 0 - (τ (M 1 0)).unop * M 0 0`. -/
@[simp, grind =]
theorem ahlforsAdjugate_mul_self_apply_one_zero (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    (ahlforsAdjugate τ M * M) 1 0 = (τ (M 0 0)).unop * M 1 0 - (τ (M 1 0)).unop * M 0 0 := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, ahlforsAdjugate_apply_one_zero, ahlforsAdjugate_apply_one_one, neg_mul,
    sub_eq_add_neg]
  abel

/-- The `(1, 1)` entry of `ahlforsAdjugate τ M * M` is
`(τ (M 0 0)).unop * M 1 1 - (τ (M 1 0)).unop * M 0 1`. -/
@[simp, grind =]
theorem ahlforsAdjugate_mul_self_apply_one_one (τ : A →+* Aᵐᵒᵖ) (M : Matrix (Fin 2) (Fin 2) A) :
    (ahlforsAdjugate τ M * M) 1 1 = (τ (M 0 0)).unop * M 1 1 - (τ (M 1 0)).unop * M 0 1 := by
  rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, ahlforsAdjugate_apply_one_zero, ahlforsAdjugate_apply_one_one, neg_mul,
    sub_eq_add_neg]
  abel

/-- When `τ` is involutive, the `(0, 0)` entry of `ahlforsAdjugate τ M * M` equals the Ahlfors
pseudo-determinant of `ahlforsAdjugate τ M`. -/
theorem ahlforsAdjugate_mul_self_zero_zero_eq_ahlforsPseudoDet {τ : A →+* Aᵐᵒᵖ}
    (hτ : ∀ x : A, (τ (τ x).unop).unop = x) (M : Matrix (Fin 2) (Fin 2) A) :
    (ahlforsAdjugate τ M * M) 0 0 = ahlforsPseudoDet τ (ahlforsAdjugate τ M) := by
  simp [ahlforsPseudoDet_def, hτ]

/-- When `τ` is involutive, the `(1, 1)` entry of `M * ahlforsAdjugate τ M` equals
`(τ (ahlforsPseudoDet τ M)).unop`. -/
theorem mul_ahlforsAdjugate_one_one_eq_tau_ahlforsPseudoDet {τ : A →+* Aᵐᵒᵖ}
    (hτ : ∀ x : A, (τ (τ x).unop).unop = x) (M : Matrix (Fin 2) (Fin 2) A) :
    (M * ahlforsAdjugate τ M) 1 1 = (τ (ahlforsPseudoDet τ M)).unop := by
  simp [ahlforsPseudoDet_def, hτ]

/-- When `τ` is involutive, the `(1, 1)` entry of `ahlforsAdjugate τ M * M` equals the `τ`-image
of its `(0, 0)` entry. -/
theorem ahlforsAdjugate_mul_self_one_one_eq_tau_zero_zero {τ : A →+* Aᵐᵒᵖ}
    (hτ : ∀ x : A, (τ (τ x).unop).unop = x) (M : Matrix (Fin 2) (Fin 2) A) :
    (ahlforsAdjugate τ M * M) 1 1 = (τ ((ahlforsAdjugate τ M * M) 0 0)).unop := by
  simp [hτ]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R` equipped with the canonical identity anti-involution
`(RingEquiv.toOpposite R).toRingHom`, `PaperLib.Matrix.ahlforsAdjugate` coincides with
`Matrix.adjugate`. -/
theorem ahlforsAdjugate_toOpposite_eq_adjugate (M : Matrix (Fin 2) (Fin 2) R) :
    ahlforsAdjugate (RingEquiv.toOpposite R).toRingHom M = M.adjugate := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Over a commutative ring `R` equipped with the canonical identity anti-involution
`(RingEquiv.toOpposite R).toRingHom`, `PaperLib.Matrix.ahlforsPseudoDet` coincides with
`Matrix.det`. -/
theorem ahlforsPseudoDet_toOpposite_eq_det (M : Matrix (Fin 2) (Fin 2) R) :
    ahlforsPseudoDet (RingEquiv.toOpposite R).toRingHom M = M.det := by
  rw [det_fin_two]
  simp [ahlforsPseudoDet_def]

end CommRing

section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- When `x ↦ (τ x).unop` is `R`-linear on an `R`-algebra `A`, `PaperLib.Matrix.ahlforsAdjugate τ`
commutes with `R`-scalar multiplication. -/
theorem ahlforsAdjugate_smul {τ : A →+* Aᵐᵒᵖ}
    (hsmul : ∀ (r : R) (x : A), (τ (r • x)).unop = r • (τ x).unop)
    (r : R) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsAdjugate τ (r • M) = r • ahlforsAdjugate τ M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hsmul]

/-- When `x ↦ (τ x).unop` is `R`-linear on an `R`-algebra `A`, scaling `M` by `r : R` multiplies
`PaperLib.Matrix.ahlforsPseudoDet τ M` by `r ^ 2`. -/
theorem ahlforsPseudoDet_smul {τ : A →+* Aᵐᵒᵖ}
    (hsmul : ∀ (r : R) (x : A), (τ (r • x)).unop = r • (τ x).unop)
    (r : R) (M : Matrix (Fin 2) (Fin 2) A) :
    ahlforsPseudoDet τ (r • M) = r ^ 2 • ahlforsPseudoDet τ M := by
  rw [ahlforsPseudoDet_def, ahlforsPseudoDet_def, _root_.Matrix.smul_apply,
    _root_.Matrix.smul_apply, _root_.Matrix.smul_apply, _root_.Matrix.smul_apply, hsmul, hsmul,
    smul_mul_smul_comm, smul_mul_smul_comm, sq, smul_sub]

/-- Characterization of when `M * ahlforsAdjugate τ M` equals the central scalar matrix
`algebraMap R (Matrix (Fin 2) (Fin 2) A) r` under an involutive anti-endomorphism `τ` fixing
`algebraMap R A`: the pseudo-determinant equals `algebraMap R A r` and both row products
`M 0 0 * (τ (M 0 1)).unop` and `M 1 0 * (τ (M 1 1)).unop` are fixed by `x ↦ (τ x).unop`. -/
theorem mul_ahlforsAdjugate_eq_algebraMap_iff {τ : A →+* Aᵐᵒᵖ}
    (hτ : ∀ x : A, (τ (τ x).unop).unop = x)
    (hR : ∀ r : R, (τ (algebraMap R A r)).unop = algebraMap R A r)
    (M : Matrix (Fin 2) (Fin 2) A) (r : R) :
    M * ahlforsAdjugate τ M = algebraMap R (Matrix (Fin 2) (Fin 2) A) r ↔
      ahlforsPseudoDet τ M = algebraMap R A r ∧
        (τ (M 0 0 * (τ (M 0 1)).unop)).unop = M 0 0 * (τ (M 0 1)).unop ∧
        (τ (M 1 0 * (τ (M 1 1)).unop)).unop = M 1 0 * (τ (M 1 1)).unop := by
  have h01 : (τ (M 0 0 * (τ (M 0 1)).unop)).unop = M 0 1 * (τ (M 0 0)).unop := by
    simp [hτ]
  have h10 : (τ (M 1 0 * (τ (M 1 1)).unop)).unop = M 1 1 * (τ (M 1 0)).unop := by
    simp [hτ]
  constructor
  · intro h
    have h00 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 0 0) h
    have h01' := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 0 1) h
    have h10' := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 1 0) h
    simp only [Fin.isValue, mul_ahlforsAdjugate_apply_zero_zero, algebraMap_matrix_apply,
      ↓reduceIte, mul_ahlforsAdjugate_apply_zero_one, zero_ne_one,
      mul_ahlforsAdjugate_apply_one_zero, one_ne_zero] at h00 h01' h10'
    refine ⟨h00, ?_, ?_⟩
    · rw [h01, sub_eq_zero.mp h01']
    · rw [h10, ← sub_eq_zero.mp h10']
  · rintro ⟨hdet, hs01, hs10⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [algebraMap_matrix_apply] using hdet
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_ahlforsAdjugate_apply_zero_one,
        algebraMap_matrix_apply, zero_ne_one, ↓reduceIte, sub_eq_zero]
      rwa [← h01]
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, mul_ahlforsAdjugate_apply_one_zero,
        algebraMap_matrix_apply, one_ne_zero, ↓reduceIte, sub_eq_zero]
      rw [← h10, hs10]
    · simp only [Fin.mk_one, Fin.isValue, mul_ahlforsAdjugate_apply_one_one,
        algebraMap_matrix_apply, ↓reduceIte]
      have hdet' := congr_arg (fun x : A ↦ (τ x).unop) hdet
      simpa [ahlforsPseudoDet_def, hτ, hR] using hdet'

/-- Dual characterization of when `ahlforsAdjugate τ M * M` equals the central scalar matrix
`algebraMap R (Matrix (Fin 2) (Fin 2) A) r` under an involutive anti-endomorphism `τ` fixing
`algebraMap R A`. -/
theorem ahlforsAdjugate_mul_self_eq_algebraMap_iff {τ : A →+* Aᵐᵒᵖ}
    (hτ : ∀ x : A, (τ (τ x).unop).unop = x)
    (hR : ∀ r : R, (τ (algebraMap R A r)).unop = algebraMap R A r)
    (M : Matrix (Fin 2) (Fin 2) A) (r : R) :
    ahlforsAdjugate τ M * M = algebraMap R (Matrix (Fin 2) (Fin 2) A) r ↔
      (τ (M 1 1)).unop * M 0 0 - (τ (M 0 1)).unop * M 1 0 = algebraMap R A r ∧
        (τ ((τ (M 0 0)).unop * M 1 0)).unop = (τ (M 0 0)).unop * M 1 0 ∧
        (τ ((τ (M 0 1)).unop * M 1 1)).unop = (τ (M 0 1)).unop * M 1 1 := by
  have h10 : (τ ((τ (M 0 0)).unop * M 1 0)).unop = (τ (M 1 0)).unop * M 0 0 := by
    simp [hτ]
  have h01 : (τ ((τ (M 0 1)).unop * M 1 1)).unop = (τ (M 1 1)).unop * M 0 1 := by
    simp [hτ]
  constructor
  · intro h
    have h00 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 0 0) h
    have h01' := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 0 1) h
    have h10' := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 1 0) h
    simp only [Fin.isValue, ahlforsAdjugate_mul_self_apply_zero_zero, algebraMap_matrix_apply,
      ↓reduceIte, ahlforsAdjugate_mul_self_apply_zero_one, zero_ne_one,
      ahlforsAdjugate_mul_self_apply_one_zero, one_ne_zero] at h00 h01' h10'
    refine ⟨h00, ?_, ?_⟩
    · rw [h10, ← sub_eq_zero.mp h10']
    · rw [h01, sub_eq_zero.mp h01']
  · rintro ⟨hdet, hs10, hs01⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [algebraMap_matrix_apply] using hdet
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ahlforsAdjugate_mul_self_apply_zero_one,
        algebraMap_matrix_apply, zero_ne_one, ↓reduceIte, sub_eq_zero]
      rwa [← h01]
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, ahlforsAdjugate_mul_self_apply_one_zero,
        algebraMap_matrix_apply, one_ne_zero, ↓reduceIte, sub_eq_zero]
      rw [← h10, hs10]
    · simp only [Fin.mk_one, Fin.isValue, ahlforsAdjugate_mul_self_apply_one_one,
        algebraMap_matrix_apply, ↓reduceIte]
      have hdet' := congr_arg (fun x : A ↦ (τ x).unop) hdet
      simpa [hτ, hR] using hdet'

/-- Multiplicative closure of right scalar-adjugate matrices: if
`M * ahlforsAdjugate τ M = algebraMap R _ r₁` and `N * ahlforsAdjugate τ N = algebraMap R _ r₂`,
then `(M * N) * ahlforsAdjugate τ (M * N) = algebraMap R _ (r₁ * r₂)`. -/
theorem mul_ahlforsAdjugate_mul {τ : A →+* Aᵐᵒᵖ} {M N : Matrix (Fin 2) (Fin 2) A} {r₁ r₂ : R}
    (hM : M * ahlforsAdjugate τ M = algebraMap R (Matrix (Fin 2) (Fin 2) A) r₁)
    (hN : N * ahlforsAdjugate τ N = algebraMap R (Matrix (Fin 2) (Fin 2) A) r₂) :
    (M * N) * ahlforsAdjugate τ (M * N) = algebraMap R (Matrix (Fin 2) (Fin 2) A) (r₁ * r₂) := by
  calc
    (M * N) * ahlforsAdjugate τ (M * N)
        = M * (N * ahlforsAdjugate τ N) * ahlforsAdjugate τ M := by
          rw [ahlforsAdjugate_mul, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc,
            _root_.Matrix.mul_assoc]
    _ = M * algebraMap R (Matrix (Fin 2) (Fin 2) A) r₂ * ahlforsAdjugate τ M := by rw [hN]
    _ = algebraMap R (Matrix (Fin 2) (Fin 2) A) r₂ * (M * ahlforsAdjugate τ M) := by
          rw [← Algebra.commutes r₂ M, _root_.Matrix.mul_assoc]
    _ = algebraMap R (Matrix (Fin 2) (Fin 2) A) (r₁ * r₂) := by
          rw [hM, ← map_mul, mul_comm]

/-- Multiplicative closure of left scalar-adjugate matrices: if
`ahlforsAdjugate τ M * M = algebraMap R _ r₁` and `ahlforsAdjugate τ N * N = algebraMap R _ r₂`,
then `ahlforsAdjugate τ (M * N) * (M * N) = algebraMap R _ (r₁ * r₂)`. -/
theorem ahlforsAdjugate_mul_self_mul {τ : A →+* Aᵐᵒᵖ} {M N : Matrix (Fin 2) (Fin 2) A} {r₁ r₂ : R}
    (hM : ahlforsAdjugate τ M * M = algebraMap R (Matrix (Fin 2) (Fin 2) A) r₁)
    (hN : ahlforsAdjugate τ N * N = algebraMap R (Matrix (Fin 2) (Fin 2) A) r₂) :
    ahlforsAdjugate τ (M * N) * (M * N) = algebraMap R (Matrix (Fin 2) (Fin 2) A) (r₁ * r₂) := by
  calc
    ahlforsAdjugate τ (M * N) * (M * N)
        = ahlforsAdjugate τ N * (ahlforsAdjugate τ M * M) * N := by
          rw [ahlforsAdjugate_mul, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc,
            _root_.Matrix.mul_assoc]
    _ = ahlforsAdjugate τ N * algebraMap R (Matrix (Fin 2) (Fin 2) A) r₁ * N := by rw [hM]
    _ = algebraMap R (Matrix (Fin 2) (Fin 2) A) r₁ * (ahlforsAdjugate τ N * N) := by
          rw [← Algebra.commutes r₁ (ahlforsAdjugate τ N), _root_.Matrix.mul_assoc]
    _ = algebraMap R (Matrix (Fin 2) (Fin 2) A) (r₁ * r₂) := by
          rw [hN, ← map_mul]

/-- When `M * ahlforsAdjugate τ M = algebraMap R _ r₁` and
`N * ahlforsAdjugate τ N = algebraMap R _ r₂`, the Ahlfors pseudo-determinant of `M * N` equals
both `algebraMap R A (r₁ * r₂)` and `ahlforsPseudoDet τ M * ahlforsPseudoDet τ N`. -/
theorem ahlforsPseudoDet_mul_of_mul_ahlforsAdjugate {τ : A →+* Aᵐᵒᵖ}
    {M N : Matrix (Fin 2) (Fin 2) A} {r₁ r₂ : R}
    (hM : M * ahlforsAdjugate τ M = algebraMap R (Matrix (Fin 2) (Fin 2) A) r₁)
    (hN : N * ahlforsAdjugate τ N = algebraMap R (Matrix (Fin 2) (Fin 2) A) r₂) :
    ahlforsPseudoDet τ (M * N) = algebraMap R A (r₁ * r₂) ∧
      ahlforsPseudoDet τ (M * N) = ahlforsPseudoDet τ M * ahlforsPseudoDet τ N := by
  have hMN := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 0 0) (mul_ahlforsAdjugate_mul hM hN)
  have hM0 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 0 0) hM
  have hN0 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 0 0) hN
  simp only [Fin.isValue, mul_ahlforsAdjugate_apply_zero_zero, algebraMap_matrix_apply,
    ↓reduceIte] at hMN hM0 hN0
  exact ⟨hMN, by rw [hMN, map_mul, ← hM0, ← hN0]⟩

/-- Constructive unit in `(Matrix (Fin 2) (Fin 2) A)ˣ` attached to a matrix `M` whose right and
left Ahlfors-adjugate products equal `algebraMap R _ (u : R)` for a scalar unit `u : Rˣ`, with
explicit inverse `(↑u⁻¹ : R) • ahlforsAdjugate τ M`. -/
def unitOfAhlforsAdjugate {τ : A →+* Aᵐᵒᵖ} {M : Matrix (Fin 2) (Fin 2) A} {u : Rˣ}
    (hM₁ : M * ahlforsAdjugate τ M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R))
    (hM₂ : ahlforsAdjugate τ M * M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R)) :
    (Matrix (Fin 2) (Fin 2) A)ˣ where
  val := M
  inv := (↑u⁻¹ : R) • ahlforsAdjugate τ M
  val_inv := by
    rw [mul_smul_comm, hM₁, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]
  inv_val := by
    rw [smul_mul_assoc, hM₂, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]

/-- The underlying matrix of `unitOfAhlforsAdjugate hM₁ hM₂` is `M`. -/
@[simp, grind =]
theorem val_unitOfAhlforsAdjugate {τ : A →+* Aᵐᵒᵖ} {M : Matrix (Fin 2) (Fin 2) A} {u : Rˣ}
    (hM₁ : M * ahlforsAdjugate τ M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R))
    (hM₂ : ahlforsAdjugate τ M * M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R)) :
    (unitOfAhlforsAdjugate hM₁ hM₂ : Matrix (Fin 2) (Fin 2) A) = M :=
  by rfl

/-- The underlying inverse matrix of `unitOfAhlforsAdjugate hM₁ hM₂` is
`(↑u⁻¹ : R) • ahlforsAdjugate τ M`. -/
@[simp, grind =]
theorem val_inv_unitOfAhlforsAdjugate {τ : A →+* Aᵐᵒᵖ} {M : Matrix (Fin 2) (Fin 2) A} {u : Rˣ}
    (hM₁ : M * ahlforsAdjugate τ M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R))
    (hM₂ : ahlforsAdjugate τ M * M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R)) :
    (↑(unitOfAhlforsAdjugate hM₁ hM₂)⁻¹ : Matrix (Fin 2) (Fin 2) A) =
      (↑u⁻¹ : R) • ahlforsAdjugate τ M :=
  by rfl

/-- If both `M * ahlforsAdjugate τ M` and `ahlforsAdjugate τ M * M` equal `algebraMap R _ (u : R)`
for `u : Rˣ`, then `M` is a unit in `Matrix (Fin 2) (Fin 2) A`. -/
theorem isUnit_of_mul_ahlforsAdjugate_eq_algebraMap {τ : A →+* Aᵐᵒᵖ}
    {M : Matrix (Fin 2) (Fin 2) A} {u : Rˣ}
    (hM₁ : M * ahlforsAdjugate τ M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R))
    (hM₂ : ahlforsAdjugate τ M * M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R)) :
    IsUnit M :=
  (unitOfAhlforsAdjugate hM₁ hM₂).isUnit

/-- Explicit `Ring.inverse` formula `(↑u⁻¹ : R) • ahlforsAdjugate τ M` when both two-sided Ahlfors
adjugate products of `M` equal `algebraMap R _ (u : R)` for `u : Rˣ`. -/
theorem ringInverse_of_mul_ahlforsAdjugate_eq_algebraMap {τ : A →+* Aᵐᵒᵖ}
    {M : Matrix (Fin 2) (Fin 2) A} {u : Rˣ}
    (hM₁ : M * ahlforsAdjugate τ M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R))
    (hM₂ : ahlforsAdjugate τ M * M = algebraMap R (Matrix (Fin 2) (Fin 2) A) (u : R)) :
    Ring.inverse M = (↑u⁻¹ : R) • ahlforsAdjugate τ M := by
  simpa using Ring.inverse_unit (unitOfAhlforsAdjugate hM₁ hM₂)

end Algebra

section NoncommWitnesses

/-- Matrix transpose on $2 \times 2$ matrices over a commutative ring `R`, packaged as a ring
anti-endomorphism `Matrix (Fin 2) (Fin 2) R →+* (Matrix (Fin 2) (Fin 2) R)ᵐᵒᵖ`. -/
def transposeAntiHom (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R →+* (Matrix (Fin 2) (Fin 2) R)ᵐᵒᵖ :=
  (transposeRingEquiv (Fin 2) R).toRingHom

/-- Explicit ring-homomorphism formula defining `PaperLib.Matrix.transposeAntiHom`. -/
theorem transposeAntiHom_def (R : Type*) [CommRing R] :
    transposeAntiHom R = (transposeRingEquiv (Fin 2) R).toRingHom :=
  by rfl

/-- Applying `transposeAntiHom R` to a $2 \times 2$ matrix `X` yields `MulOpposite.op Xᵀ`. -/
@[simp, grind =]
theorem transposeAntiHom_apply {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    transposeAntiHom R X = MulOpposite.op Xᵀ :=
  by rfl

/-- `PaperLib.Matrix.transposeAntiHom R` is involutive on `Matrix (Fin 2) (Fin 2) R`. -/
theorem transposeAntiHom_involutive (R : Type*) [CommRing R]
    (X : Matrix (Fin 2) (Fin 2) R) :
    (transposeAntiHom R (transposeAntiHom R X).unop).unop = X := by
  simp

/-- Noncommutative separation witness: over `A = Matrix (Fin 2) (Fin 2) ℤ` with
`τ = transposeAntiHom ℤ`, there exist unitriangular $2 \times 2$ block matrices `M, N` violating
off-diagonal `τ`-symmetry with `ahlforsPseudoDet τ M = 1` and `ahlforsPseudoDet τ N = 1`, yet
`ahlforsPseudoDet τ (M * N) = Matrix.of ![![0, 0], ![0, 1]]` and hence
`ahlforsPseudoDet τ (M * N) ≠ ahlforsPseudoDet τ M * ahlforsPseudoDet τ N`. -/
theorem exists_ahlforsPseudoDet_mul_ne :
    ∃ M N : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      (transposeAntiHom ℤ (M 0 0 * (transposeAntiHom ℤ (M 0 1)).unop)).unop ≠
        M 0 0 * (transposeAntiHom ℤ (M 0 1)).unop ∧
      (transposeAntiHom ℤ (N 1 0 * (transposeAntiHom ℤ (N 1 1)).unop)).unop ≠
        N 1 0 * (transposeAntiHom ℤ (N 1 1)).unop ∧
      ahlforsPseudoDet (transposeAntiHom ℤ) M = 1 ∧
      ahlforsPseudoDet (transposeAntiHom ℤ) N = 1 ∧
      ahlforsPseudoDet (transposeAntiHom ℤ) (M * N) = _root_.Matrix.of ![![0, 0], ![0, 1]] ∧
      ahlforsPseudoDet (transposeAntiHom ℤ) (M * N) ≠
        ahlforsPseudoDet (transposeAntiHom ℤ) M *
          ahlforsPseudoDet (transposeAntiHom ℤ) N := by
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![0, 1], ![0, 0]]
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
    _root_.Matrix.of ![![1, E01], ![0, 1]]
  let N : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
    _root_.Matrix.of ![![1, 0], ![E01, 1]]
  refine ⟨M, N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 0 1) h
    simp [M, E01] at h01
  · intro h
    have h01 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 0 1) h
    simp [N, E01] at h01
  · simp [M, ahlforsPseudoDet_def]
  · simp [N, ahlforsPseudoDet_def]
  · decide
  · decide

/-- Positive non-vacuity witness: over `A = Matrix (Fin 2) (Fin 2) ℤ` with
`τ = transposeAntiHom ℤ`, there exists an explicit non-scalar, non-identity $2 \times 2$ block
matrix `M` satisfying `ahlforsPseudoDet τ M = 2` and both
`M * ahlforsAdjugate τ M = algebraMap ℤ _ 2` and `ahlforsAdjugate τ M * M = algebraMap ℤ _ 2`. -/
theorem exists_nonscalar_mul_ahlforsAdjugate_eq_two :
    ∃ M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      M ≠ 1 ∧ (∀ r : ℤ, M ≠ algebraMap ℤ (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) r) ∧
      ahlforsPseudoDet (transposeAntiHom ℤ) M = 2 ∧
      M * ahlforsAdjugate (transposeAntiHom ℤ) M =
        algebraMap ℤ (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) 2 ∧
      ahlforsAdjugate (transposeAntiHom ℤ) M * M =
        algebraMap ℤ (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) 2 := by
  let P : Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![0, 1], ![1, 0]]
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
    _root_.Matrix.of ![![1, P], ![-P, 1]]
  have hM1 :
      M * ahlforsAdjugate (transposeAntiHom ℤ) M =
        algebraMap ℤ (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) 2 := by
    ext i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [M, P, _root_.Matrix.mul_apply, Fin.sum_univ_two, algebraMap_matrix_apply]
  refine ⟨M, ?_, ?_, ?_, hM1, ?_⟩
  · intro h1
    have h := congr_arg (fun X : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ↦ X 0 1 0 1) h1
    simp [M, P] at h
  · intro r hr
    have h := congr_arg (fun X : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ↦ X 0 1 0 1) hr
    simp [M, P, algebraMap_matrix_apply] at h
  · have h00 :=
      congr_arg (fun X : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ↦ X 0 0) hM1
    simpa [algebraMap_matrix_apply] using h00
  · ext i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [M, P, _root_.Matrix.mul_apply, Fin.sum_univ_two, algebraMap_matrix_apply]

end NoncommWitnesses

end PaperLib.Matrix
