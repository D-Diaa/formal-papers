/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Groebner.MatrixPolynomial
public import TauCeti.Algebra.Star.StarPolynomial

/-!
# Free Star-Algebra Presentations and Matrix Star-Polynomial Evaluations

This module bridges the concrete monoid $*$-algebra `FreeStarPoly R g` of words in $2g$ letters
and rectangular matrix $*$-polynomial spaces `MatrixNCPoly R ν ℓ g` with the universal free unital
$*$-algebra `TauCeti.StarPolynomial R (Fin g)` over a commutative $*$-semiring $R$. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FreeStarGen.equivProdBool`, `PaperLib.FreeStarGen.wordEquivProdBool`: generator
  alphabet equivalence with `Fin g × Bool` intertwining `star` with bit-negation, and the induced
  free-monoid isomorphism.
* `PaperLib.FreeStarPoly.toStarPolynomialAlgEquiv`, `PaperLib.FreeStarPoly.toStarPolynomialEquiv`:
  unital $R$-algebra and unital $R$-linear $*$-algebra isomorphisms between `FreeStarPoly R g` and
  `TauCeti.StarPolynomial R (Fin g)`.
* `PaperLib.FreeStarPoly.liftStarAlgHom`: universal $*$-algebra lifting equivalence identifying
  tuples `Fin g → A` in a conjugate-linear unital $R$-linear $*$-algebra (`StarModule R A`) with
  unital $R$-linear $*$-algebra homomorphisms `FreeStarPoly R g →⋆ₐ[R] A`.
* `PaperLib.StarAlgHom.mapMatrix`, `PaperLib.StarAlgEquiv.mapMatrixEquiv`,
  `PaperLib.Matrix.compStarAlgEquiv`: entrywise matrix $*$-algebra functors and the nested
  block-matrix unblocking $*$-isomorphism.
* `PaperLib.MatrixNCPoly.toMatrixStarPolynomialEquiv`,
  `PaperLib.MatrixNCPoly.liftMatrixLinearMap`, `PaperLib.MatrixNCPoly.liftStarAlgHom`: matrix
  free-$*$-algebra isomorphism and rectangular/square operator-tuple matrix evaluations.

## Main results

* `PaperLib.FreeStarPoly.toStarPolynomialAlgEquiv_map_star`,
  `PaperLib.FreeStarPoly.isSelfAdjoint_toStarPolynomialEquiv_iff`: involution compatibility and
  self-adjoint identification across `PaperLib.FreeStarPoly.toStarPolynomialEquiv`.
* `PaperLib.FreeStarPoly.starAlgHom_ext`, `PaperLib.FreeStarPoly.liftStarAlgHom_unique`,
  `PaperLib.FreeStarPoly.isSelfAdjoint_liftStarAlgHom`,
  `PaperLib.FreeStarPoly.liftStarAlgHom_eq_eval`: generator extensionality, uniqueness,
  self-adjoint preservation, and agreement with concrete word-by-word matrix evaluation on
  `Matrix m m R`.
* `PaperLib.StarAlgHom.mapMatrix_id`, `PaperLib.StarAlgHom.mapMatrix_comp`,
  `PaperLib.StarAlgEquiv.mapMatrixEquiv_symm`: functoriality of entrywise matrix $*$-algebra
  lifting.
* `PaperLib.MatrixNCPoly.isHermitian_toMatrixStarPolynomialEquiv_iff`,
  `PaperLib.MatrixNCPoly.liftMatrixLinearMap_conjTranspose`,
  `PaperLib.MatrixNCPoly.liftMatrixLinearMap_tensorPoly`,
  `PaperLib.MatrixNCPoly.isHermitian_liftStarAlgHom`,
  `PaperLib.MatrixNCPoly.isSelfAdjoint_liftStarAlgHom`,
  `PaperLib.MatrixNCPoly.isSymm_liftStarAlgHom`: Hermitian, self-adjoint, symmetric, and tensor
  compatibility of matrix $*$-polynomial evaluation.
* `PaperLib.MatrixNCPoly.compStarAlgEquiv_comp_liftStarAlgHom`,
  `PaperLib.MatrixNCPoly.compStarAlgEquiv_liftStarAlgHom_apply`: Kronecker block compatibility
  recovering `MatrixNCPoly.evalStarAlgHom` via `PaperLib.Matrix.compStarAlgEquiv`.
* `PaperLib.MatrixNCPoly.exists_int_two_by_two_liftStarAlgHom_mul_ne_comm`,
  `PaperLib.MatrixNCPoly.exists_int_two_by_two_isHermitian_mul_ne_comm`,
  `PaperLib.MatrixNCPoly.exists_int_two_by_two_not_isHermitian`: $2 \times 2$ integer
  noncommuting Hermitian and non-Hermitian matrix $*$-polynomial existence theorems.

## References

* V. I. Paulsen, *Completely Bounded Maps and Operator Algebras* (2002), Cambridge Studies in
  Advanced Mathematics 78, Chapter 1, doi:10.1017/cbo9780511546631, ISBN 978-0-521-81669-4.
* P. M. Cohn, *Basic Algebra: Groups, Rings and Fields* (2003), Springer, London, ISBN
  1-85233-587-4.
* A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability* (2006), London
  Mathematical Society Lecture Note Series 335, Lecture 4, doi:10.1017/cbo9780511735127, ISBN
  978-0-521-85852-6.
* J. W. Helton, I. Klep, and S. McCullough, *Free Convex Algebraic Geometry* (2013), Semidefinite
  Optimization and Convex Algebraic Geometry, MOS-SIAM Series on Optimization 13, 341--405,
  doi:10.1137/1.9781611972290.ch8.
-/

public section

open scoped Matrix

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

section FreeStarPolynomialBridge

namespace FreeStarGen

variable {g : ℕ}

/-- Equivalence between the $2g$-element $*$-alphabet `FreeStarGen g` and `Fin g × Bool`, mapping
`FreeStarGen.x i ↦ (i, false)` and `FreeStarGen.xStar i ↦ (i, true)`. -/
def equivProdBool : FreeStarGen g ≃ Fin g × Bool where
  toFun
    | FreeStarGen.x i => (i, false)
    | FreeStarGen.xStar i => (i, true)
  invFun
    | (i, false) => FreeStarGen.x i
    | (i, true) => FreeStarGen.xStar i
  left_inv a := by cases a <;> rfl
  right_inv | (_, false) | (_, true) => rfl

/-- Explicit formula for `PaperLib.FreeStarGen.equivProdBool`. -/
lemma equivProdBool_def (a : FreeStarGen g) :
    equivProdBool a =
      match a with | FreeStarGen.x i => (i, false) | FreeStarGen.xStar i => (i, true) := by
  rfl

/-- `PaperLib.FreeStarGen.equivProdBool` maps `FreeStarGen.x i` to `(i, false)`. -/
@[simp, grind =] lemma equivProdBool_x (i : Fin g) :
    equivProdBool (FreeStarGen.x i) = (i, false) := by rfl

/-- `PaperLib.FreeStarGen.equivProdBool` maps `FreeStarGen.xStar i` to `(i, true)`. -/
@[simp, grind =] lemma equivProdBool_xStar (i : Fin g) :
    equivProdBool (FreeStarGen.xStar i) = (i, true) := by rfl

/-- The inverse of `PaperLib.FreeStarGen.equivProdBool` maps `(i, false)` to `FreeStarGen.x i`. -/
@[simp, grind =] lemma equivProdBool_symm_false (i : Fin g) :
    equivProdBool.symm (i, false) = FreeStarGen.x i := by rfl

/-- The inverse of `PaperLib.FreeStarGen.equivProdBool` maps `(i, true)` to
`FreeStarGen.xStar i`. -/
@[simp, grind =] lemma equivProdBool_symm_true (i : Fin g) :
    equivProdBool.symm (i, true) = FreeStarGen.xStar i := by rfl

/-- `PaperLib.FreeStarGen.equivProdBool` intertwines the generator involution `star` with
bit-negation `x ↦ (x.1, !x.2)` on `Fin g × Bool`. -/
@[simp, grind =]
lemma equivProdBool_star (a : FreeStarGen g) :
    equivProdBool (star a) = ((equivProdBool a).1, !(equivProdBool a).2) := by
  cases a <;> simp

/-- `PaperLib.FreeStarGen.equivProdBool.symm` intertwines bit-negation on `Fin g × Bool` with
`star` on `FreeStarGen g`. -/
@[simp, grind =]
lemma equivProdBool_symm_not (b : Fin g × Bool) :
    equivProdBool.symm (b.1, !b.2) = star (equivProdBool.symm b) := by
  rcases b with ⟨i, false | true⟩ <;> simp

variable (g) in
/-- Canonical multiplicative isomorphism between `FreeMonoid (FreeStarGen g)` and
`FreeMonoid (Fin g × Bool)` induced letterwise by `PaperLib.FreeStarGen.equivProdBool`. -/
def wordEquivProdBool : FreeMonoid (FreeStarGen g) ≃* FreeMonoid (Fin g × Bool) where
  toFun := FreeMonoid.map equivProdBool
  invFun := FreeMonoid.map equivProdBool.symm
  left_inv w := by ext1; simp
  right_inv m := by ext1; simp
  map_mul' := map_mul (FreeMonoid.map equivProdBool)

/-- Evaluation formula for `PaperLib.FreeStarGen.wordEquivProdBool` on words. -/
@[simp, grind =] lemma wordEquivProdBool_apply (w : FreeMonoid (FreeStarGen g)) :
    wordEquivProdBool g w = FreeMonoid.map equivProdBool w := by rfl

/-- Evaluation formula for the inverse of `PaperLib.FreeStarGen.wordEquivProdBool` on words. -/
@[simp, grind =] lemma wordEquivProdBool_symm_apply (m : FreeMonoid (Fin g × Bool)) :
    (wordEquivProdBool g).symm m = FreeMonoid.map equivProdBool.symm m := by rfl

/-- `PaperLib.FreeStarGen.wordEquivProdBool` maps a single-letter word `FreeMonoid.of a` to
`FreeMonoid.of (equivProdBool a)`. -/
@[grind =]
lemma wordEquivProdBool_of (a : FreeStarGen g) :
    wordEquivProdBool g (FreeMonoid.of a) = FreeMonoid.of (equivProdBool a) := by rfl

end FreeStarGen

namespace FreeStarPoly

section AlgEquiv

variable {R : Type*} [CommSemiring R] {g : ℕ}

variable (R g) in
/-- Canonical unital $R$-algebra isomorphism between `FreeStarPoly R g` and
`TauCeti.StarPolynomial R (Fin g)` over a commutative semiring $R$. -/
noncomputable def toStarPolynomialAlgEquiv :
    FreeStarPoly R g ≃ₐ[R] TauCeti.StarPolynomial R (Fin g) :=
  (MonoidAlgebra.domCongr R R (FreeStarGen.wordEquivProdBool g)).trans
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.trans
      (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm)

variable (R g) in
/-- Explicit formula for `PaperLib.FreeStarPoly.toStarPolynomialAlgEquiv`. -/
lemma toStarPolynomialAlgEquiv_def :
    toStarPolynomialAlgEquiv R g =
      (MonoidAlgebra.domCongr R R (FreeStarGen.wordEquivProdBool g)).trans
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.trans
          (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm) := by
  rfl

private lemma toStarPolynomialAlgEquiv_single_of (a : FreeStarGen g) :
    toStarPolynomialAlgEquiv R g (MonoidAlgebra.single (FreeMonoid.of a) 1) =
      (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm
        (FreeAlgebra.ι R (FreeStarGen.equivProdBool a)) := by
  simp [toStarPolynomialAlgEquiv_def, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- `PaperLib.FreeStarPoly.toStarPolynomialAlgEquiv` sends each coordinate variable $x_i$ to
`TauCeti.StarPolynomial.X i`. -/
@[simp, grind =]
lemma toStarPolynomialAlgEquiv_x (i : Fin g) :
    toStarPolynomialAlgEquiv R g (FreeStarPoly.x R i) = TauCeti.StarPolynomial.X i := by
  rw [FreeStarPoly.x_eq_monomial, FreeStarPoly.monomial_eq_single, FreeStarGen.wordX_eq_of,
    toStarPolynomialAlgEquiv_single_of, FreeStarGen.equivProdBool_x]
  exact (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm_apply_eq.mpr
    (TauCeti.StarPolynomial.toFreeAlgebra_X i).symm

private lemma symm_toFreeAlgebra_ι_false (i : Fin g) :
    (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm (FreeAlgebra.ι R (i, false)) =
      TauCeti.StarPolynomial.X i :=
  (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm_apply_eq.mpr
    (TauCeti.StarPolynomial.toFreeAlgebra_X i).symm

end AlgEquiv

section StarAlgEquiv

variable {R : Type*} [CommSemiring R] [StarRing R] {g : ℕ}

private lemma symm_toFreeAlgebra_ι_true (i : Fin g) :
    (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm (FreeAlgebra.ι R (i, true)) =
      star (TauCeti.StarPolynomial.X i) :=
  (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm_apply_eq.mpr
    (TauCeti.StarPolynomial.toFreeAlgebra_star_X i).symm

private lemma star_symm_toFreeAlgebra_ι (b : Fin g × Bool) :
    star ((TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm (FreeAlgebra.ι R b)) =
      (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm (FreeAlgebra.ι R (b.1, !b.2)) := by
  rcases b with ⟨i, false | true⟩
  · change star ((TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm
        (FreeAlgebra.ι R (i, false))) =
      (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm (FreeAlgebra.ι R (i, true))
    rw [symm_toFreeAlgebra_ι_false, symm_toFreeAlgebra_ι_true]
  · change star ((TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm
        (FreeAlgebra.ι R (i, true))) =
      (TauCeti.StarPolynomial.toFreeAlgebra R (Fin g)).symm (FreeAlgebra.ι R (i, false))
    rw [symm_toFreeAlgebra_ι_true, star_star, symm_toFreeAlgebra_ι_false]

/-- `PaperLib.FreeStarPoly.toStarPolynomialAlgEquiv` commutes with `star` over any commutative
$*$-semiring $R$. -/
@[simp, grind =]
lemma toStarPolynomialAlgEquiv_map_star (p : FreeStarPoly R g) :
    toStarPolynomialAlgEquiv R g (star p) = star (toStarPolynomialAlgEquiv R g p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => rw [star_add, map_add, map_add, star_add, hp₁, hp₂]
  | single w r =>
    rw [MonoidAlgebra.star_single, ← mul_one (star r), ← smul_eq_mul,
      ← MonoidAlgebra.smul_single, map_smul]
    conv_rhs =>
      rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, star_smul]
    congr 1
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [star_one, ← MonoidAlgebra.one_def, map_one, star_one]
    | of_mul a u ih =>
      rw [star_mul, ← mul_one (1 : R), ← MonoidAlgebra.single_mul_single,
        ← MonoidAlgebra.single_mul_single, map_mul, map_mul, star_mul, ih,
        FreeMonoid.star_of_eq_of_star, toStarPolynomialAlgEquiv_single_of,
        toStarPolynomialAlgEquiv_single_of, star_symm_toFreeAlgebra_ι,
        FreeStarGen.equivProdBool_star]

variable (R g) in
/-- Canonical unital $R$-linear $*$-algebra isomorphism $\Phi_{R, g}$ between `FreeStarPoly R g`
and `TauCeti.StarPolynomial R (Fin g)` over a commutative $*$-semiring $R$. -/
noncomputable def toStarPolynomialEquiv :
    FreeStarPoly R g ≃⋆ₐ[R] TauCeti.StarPolynomial R (Fin g) :=
  StarAlgEquiv.ofAlgEquiv (toStarPolynomialAlgEquiv R g) toStarPolynomialAlgEquiv_map_star

variable (R g) in
/-- Explicit formula for `PaperLib.FreeStarPoly.toStarPolynomialEquiv`. -/
lemma toStarPolynomialEquiv_def :
    toStarPolynomialEquiv R g =
      StarAlgEquiv.ofAlgEquiv (toStarPolynomialAlgEquiv R g) toStarPolynomialAlgEquiv_map_star := by
  rfl

/-- The underlying $R$-algebra isomorphism of `PaperLib.FreeStarPoly.toStarPolynomialEquiv` is
`PaperLib.FreeStarPoly.toStarPolynomialAlgEquiv`. -/
@[simp, grind =] lemma toStarPolynomialEquiv_toAlgEquiv :
    (toStarPolynomialEquiv R g).toAlgEquiv = toStarPolynomialAlgEquiv R g := by rfl

/-- `PaperLib.FreeStarPoly.toStarPolynomialEquiv` sends each coordinate generator $x_i$ to
`TauCeti.StarPolynomial.X i`. -/
@[simp, grind =]
lemma toStarPolynomialEquiv_x (i : Fin g) :
    toStarPolynomialEquiv R g (FreeStarPoly.x R i) = TauCeti.StarPolynomial.X i :=
  toStarPolynomialAlgEquiv_x i

/-- `PaperLib.FreeStarPoly.toStarPolynomialEquiv` sends each starred coordinate generator $x_i^*$
to `star (TauCeti.StarPolynomial.X i)`. -/
@[simp, grind =]
lemma toStarPolynomialEquiv_xStar (i : Fin g) :
    toStarPolynomialEquiv R g (FreeStarPoly.xStar R i) = star (TauCeti.StarPolynomial.X i) := by
  rw [← FreeStarPoly.star_x, map_star, toStarPolynomialEquiv_x]

/-- The inverse of `PaperLib.FreeStarPoly.toStarPolynomialEquiv` sends
`TauCeti.StarPolynomial.X i` to $x_i$. -/
@[simp, grind =]
lemma toStarPolynomialEquiv_symm_X (i : Fin g) :
    (toStarPolynomialEquiv R g).symm (TauCeti.StarPolynomial.X i) = FreeStarPoly.x R i :=
  (toStarPolynomialEquiv R g).symm_apply_eq.mpr (toStarPolynomialEquiv_x i).symm

/-- The inverse of `PaperLib.FreeStarPoly.toStarPolynomialEquiv` sends
`star (TauCeti.StarPolynomial.X i)` to $x_i^*$. -/
@[simp, grind =]
lemma toStarPolynomialEquiv_symm_star_X (i : Fin g) :
    (toStarPolynomialEquiv R g).symm (star (TauCeti.StarPolynomial.X i)) =
      FreeStarPoly.xStar R i :=
  (toStarPolynomialEquiv R g).symm_apply_eq.mpr (toStarPolynomialEquiv_xStar i).symm

/-- `PaperLib.FreeStarPoly.toStarPolynomialEquiv` identifies self-adjoint polynomials in
`FreeStarPoly R g` with self-adjoint elements of `TauCeti.StarPolynomial R (Fin g)`. -/
@[simp, grind =]
lemma isSelfAdjoint_toStarPolynomialEquiv_iff {p : FreeStarPoly R g} :
    IsSelfAdjoint (toStarPolynomialEquiv R g p) ↔ IsSelfAdjoint p := by
  rw [IsSelfAdjoint, IsSelfAdjoint, ← map_star]
  exact (toStarPolynomialEquiv R g).injective.eq_iff

end StarAlgEquiv

section UniversalLift

variable {R : Type*} [CommSemiring R] [StarRing R] {g : ℕ}
  {A : Type*} [Semiring A] [StarRing A] [Algebra R A] [StarModule R A]

variable (R) in
/-- Universal $*$-algebra lifting equivalence $\mathrm{ev}$ identifying generator tuples
`X : Fin g → A` in a conjugate-linear unital $R$-linear $*$-algebra $A$ (`StarModule R A`) with
unital $R$-linear $*$-algebra homomorphisms `FreeStarPoly R g →⋆ₐ[R] A`. -/
noncomputable def liftStarAlgHom : (Fin g → A) ≃ (FreeStarPoly R g →⋆ₐ[R] A) :=
  TauCeti.StarPolynomial.lift.trans
    (StarAlgEquiv.arrowCongr (toStarPolynomialEquiv R g).symm (StarAlgEquiv.refl R A))

variable (R) in
/-- Explicit formula unfolding `PaperLib.FreeStarPoly.liftStarAlgHom` at `X`. -/
lemma liftStarAlgHom_def (X : Fin g → A) :
    liftStarAlgHom R X =
      (TauCeti.StarPolynomial.lift (R := R) X).comp (toStarPolynomialEquiv R g).toStarAlgHom := by
  rfl

/-- `PaperLib.FreeStarPoly.liftStarAlgHom R X` evaluates each coordinate variable $x_i$ to
`X i`. -/
@[simp, grind =] lemma liftStarAlgHom_x (X : Fin g → A) (i : Fin g) :
    liftStarAlgHom R X (FreeStarPoly.x R i) = X i := by
  simp [liftStarAlgHom_def]

/-- `PaperLib.FreeStarPoly.liftStarAlgHom R X` evaluates each starred variable $x_i^*$ to
`star (X i)`. -/
@[simp, grind =] lemma liftStarAlgHom_xStar (X : Fin g → A) (i : Fin g) :
    liftStarAlgHom R X (FreeStarPoly.xStar R i) = star (X i) := by
  simp [liftStarAlgHom_def]

/-- The inverse of `PaperLib.FreeStarPoly.liftStarAlgHom R` restricts a $*$-algebra homomorphism
`Φ` to the coordinate generators `FreeStarPoly.x R i`. -/
@[simp, grind =] lemma liftStarAlgHom_symm_apply (Φ : FreeStarPoly R g →⋆ₐ[R] A) (i : Fin g) :
    (liftStarAlgHom R).symm Φ i = Φ (FreeStarPoly.x R i) := by
  simp [liftStarAlgHom, StarAlgEquiv.symm_arrowCongr]

/-- Two unital $R$-linear $*$-algebra homomorphisms out of `FreeStarPoly R g` into a
conjugate-linear unital $R$-linear $*$-algebra $A$ are equal if they agree on all coordinate
generators $x_i$. -/
@[ext]
lemma starAlgHom_ext {Φ Ψ : FreeStarPoly R g →⋆ₐ[R] A}
    (h : ∀ i : Fin g, Φ (FreeStarPoly.x R i) = Ψ (FreeStarPoly.x R i)) : Φ = Ψ :=
  (liftStarAlgHom R).symm.injective (funext fun i ↦ by simpa using h i)

/-- Any unital $R$-linear $*$-algebra homomorphism `Φ : FreeStarPoly R g →⋆ₐ[R] A` mapping each
$x_i$ to $X_i$ coincides with `PaperLib.FreeStarPoly.liftStarAlgHom R X`. -/
lemma liftStarAlgHom_unique (X : Fin g → A) (Φ : FreeStarPoly R g →⋆ₐ[R] A)
    (hΦ : ∀ i : Fin g, Φ (FreeStarPoly.x R i) = X i) :
    Φ = liftStarAlgHom R X :=
  starAlgHom_ext fun i ↦ (hΦ i).trans (liftStarAlgHom_x X i).symm

/-- Evaluating a self-adjoint polynomial $p \in R\langle x, x^* \rangle$ via
`PaperLib.FreeStarPoly.liftStarAlgHom` yields a self-adjoint element of $A$. -/
lemma isSelfAdjoint_liftStarAlgHom {p : FreeStarPoly R g} (hp : IsSelfAdjoint p)
    (X : Fin g → A) : IsSelfAdjoint (liftStarAlgHom R X p) :=
  hp.map (liftStarAlgHom R X)

/-- On square matrix $*$-algebras `Matrix m m R` over a commutative $*$-semiring $R$, the
universal $*$-algebra lift `PaperLib.FreeStarPoly.liftStarAlgHom R X` coincides with concrete
word-by-word matrix evaluation `FreeStarPoly.eval X`. -/
lemma liftStarAlgHom_eq_eval {m : Type*} [Fintype m] [DecidableEq m]
    (X : Fin g → Matrix m m R) :
    liftStarAlgHom R X = FreeStarPoly.eval X :=
  (liftStarAlgHom_unique X (FreeStarPoly.eval X) (FreeStarPoly.eval_x X)).symm

end UniversalLift

end FreeStarPoly

end FreeStarPolynomialBridge

section MatrixStarAlgFunctors

namespace StarAlgHom

variable {m R α β γ : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
  [Semiring α] [StarRing α] [Semiring β] [StarRing β] [Semiring γ] [StarRing γ]
  [Algebra R α] [Algebra R β] [Algebra R γ]

/-- Entrywise application of a unital $R$-linear $*$-algebra homomorphism
`φ : α →⋆ₐ[R] β` induces a unital $R$-linear $*$-algebra homomorphism
`Matrix m m α →⋆ₐ[R] Matrix m m β`. -/
def mapMatrix (φ : α →⋆ₐ[R] β) : Matrix m m α →⋆ₐ[R] Matrix m m β :=
  { (φ : α →ₐ[R] β).mapMatrix with
    map_star' M := by
      ext i j
      simp [Matrix.star_eq_conjTranspose, map_star] }

/-- Explicit formula unfolding `PaperLib.StarAlgHom.mapMatrix` to `Matrix.map`. -/
lemma mapMatrix_def (φ : α →⋆ₐ[R] β) (M : Matrix m m α) :
    mapMatrix φ M = M.map φ := by rfl

/-- Entrywise evaluation formula for `PaperLib.StarAlgHom.mapMatrix`. -/
@[simp, grind =] lemma mapMatrix_apply (φ : α →⋆ₐ[R] β) (M : Matrix m m α) (i j : m) :
    mapMatrix φ M i j = φ (M i j) := by rfl

/-- `PaperLib.StarAlgHom.mapMatrix` preserves the identity $*$-algebra homomorphism. -/
@[simp]
lemma mapMatrix_id :
    mapMatrix (StarAlgHom.id R α) = StarAlgHom.id R (Matrix m m α) := by
  ext M i j
  rfl

/-- `PaperLib.StarAlgHom.mapMatrix` preserves composition of $*$-algebra homomorphisms. -/
lemma mapMatrix_comp (ψ : β →⋆ₐ[R] γ) (φ : α →⋆ₐ[R] β) :
    mapMatrix (m := m) (ψ.comp φ) = (mapMatrix ψ).comp (mapMatrix φ) := by
  ext M i j
  rfl

end StarAlgHom

namespace StarAlgEquiv

variable {m R α β : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
  [Semiring α] [StarRing α] [Semiring β] [StarRing β] [Algebra R α] [Algebra R β]

/-- Entrywise application of a unital $R$-linear $*$-algebra isomorphism `e : α ≃⋆ₐ[R] β` induces
a unital $R$-linear $*$-algebra isomorphism `Matrix m m α ≃⋆ₐ[R] Matrix m m β`. -/
def mapMatrixEquiv (e : α ≃⋆ₐ[R] β) : Matrix m m α ≃⋆ₐ[R] Matrix m m β :=
  StarAlgEquiv.ofAlgEquiv e.toAlgEquiv.mapMatrix fun M ↦ by
    ext i j
    simp [Matrix.star_eq_conjTranspose, map_star]

/-- Explicit formula unfolding `PaperLib.StarAlgEquiv.mapMatrixEquiv` to `Matrix.map`. -/
lemma mapMatrixEquiv_def (e : α ≃⋆ₐ[R] β) (M : Matrix m m α) :
    mapMatrixEquiv e M = M.map e := by rfl

/-- Entrywise evaluation formula for `PaperLib.StarAlgEquiv.mapMatrixEquiv`. -/
@[simp, grind =] lemma mapMatrixEquiv_apply (e : α ≃⋆ₐ[R] β) (M : Matrix m m α) (i j : m) :
    mapMatrixEquiv e M i j = e (M i j) := by rfl

/-- Inversion of `PaperLib.StarAlgEquiv.mapMatrixEquiv` commutes with entrywise matrix mapping. -/
@[simp, grind =]
lemma mapMatrixEquiv_symm (e : α ≃⋆ₐ[R] β) :
    (mapMatrixEquiv (m := m) e).symm = mapMatrixEquiv e.symm := by
  ext M i j
  rfl

end StarAlgEquiv

namespace Matrix

variable (I J α K : Type*) [CommSemiring K] [Semiring α] [StarRing α] [Algebra K α]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Block-unblocking unital $K$-linear $*$-algebra isomorphism $U_{I, J}$ between nested square
matrices `Matrix I I (Matrix J J α)` and Kronecker-indexed block matrices
`Matrix (I × J) (I × J) α`, upgrading `Matrix.compAlgEquiv`. -/
def compStarAlgEquiv : Matrix I I (Matrix J J α) ≃⋆ₐ[K] Matrix (I × J) (I × J) α :=
  StarAlgEquiv.ofAlgEquiv (Matrix.compAlgEquiv I J α K) fun M ↦ by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.star_eq_conjTranspose]

/-- Explicit formula unfolding `PaperLib.Matrix.compStarAlgEquiv` to `Matrix.comp`. -/
lemma compStarAlgEquiv_def (M : Matrix I I (Matrix J J α)) :
    compStarAlgEquiv I J α K M = Matrix.comp I I J J α M := by rfl

/-- Entrywise evaluation formula for `PaperLib.Matrix.compStarAlgEquiv`. -/
@[simp, grind =]
lemma compStarAlgEquiv_apply (M : Matrix I I (Matrix J J α)) (i₁ i₂ : I) (j₁ j₂ : J) :
    compStarAlgEquiv I J α K M (i₁, j₁) (i₂, j₂) = M i₁ i₂ j₁ j₂ := by rfl

/-- Entrywise evaluation formula for the inverse of `PaperLib.Matrix.compStarAlgEquiv`. -/
@[simp, grind =]
lemma compStarAlgEquiv_symm_apply (M : Matrix (I × J) (I × J) α) (i₁ i₂ : I) (j₁ j₂ : J) :
    (compStarAlgEquiv I J α K).symm M i₁ i₂ j₁ j₂ = M (i₁, j₁) (i₂, j₂) := by rfl

end Matrix

end MatrixStarAlgFunctors

section MatrixStarEvaluation

namespace MatrixNCPoly

section MatrixIso

variable {R : Type*} [CommSemiring R] [StarRing R] {d g : ℕ}

variable (R d g) in
/-- Matrix free-$*$-algebra isomorphism $\Phi_{R, d, g}$ identifying `MatrixNCPoly R d d g` with
$d \times d$ matrices over `TauCeti.StarPolynomial R (Fin g)`. -/
noncomputable def toMatrixStarPolynomialEquiv :
    MatrixNCPoly R d d g ≃⋆ₐ[R] Matrix (Fin d) (Fin d) (TauCeti.StarPolynomial R (Fin g)) :=
  StarAlgEquiv.mapMatrixEquiv (FreeStarPoly.toStarPolynomialEquiv R g)

variable (R d g) in
/-- Explicit formula for `PaperLib.MatrixNCPoly.toMatrixStarPolynomialEquiv`. -/
lemma toMatrixStarPolynomialEquiv_def :
    toMatrixStarPolynomialEquiv R d g =
      StarAlgEquiv.mapMatrixEquiv (FreeStarPoly.toStarPolynomialEquiv R g) := by
  rfl

/-- Entrywise evaluation formula for `PaperLib.MatrixNCPoly.toMatrixStarPolynomialEquiv`. -/
@[simp, grind =] lemma toMatrixStarPolynomialEquiv_apply (p : MatrixNCPoly R d d g)
    (i j : Fin d) :
    toMatrixStarPolynomialEquiv R d g p i j = FreeStarPoly.toStarPolynomialEquiv R g (p i j) := by
  rfl

/-- Entrywise evaluation formula for the inverse of
`PaperLib.MatrixNCPoly.toMatrixStarPolynomialEquiv`. -/
@[simp, grind =] lemma toMatrixStarPolynomialEquiv_symm_apply
    (M : Matrix (Fin d) (Fin d) (TauCeti.StarPolynomial R (Fin g))) (i j : Fin d) :
    (toMatrixStarPolynomialEquiv R d g).symm M i j =
      (FreeStarPoly.toStarPolynomialEquiv R g).symm (M i j) := by rfl

/-- `PaperLib.MatrixNCPoly.toMatrixStarPolynomialEquiv` identifies Hermitian $d \times d$ matrix
polynomials in `MatrixNCPoly R d d g` with Hermitian matrices over
`TauCeti.StarPolynomial R (Fin g)`. -/
@[simp, grind =]
lemma isHermitian_toMatrixStarPolynomialEquiv_iff {p : MatrixNCPoly R d d g} :
    (toMatrixStarPolynomialEquiv R d g p).IsHermitian ↔ p.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, ← map_star]
  exact (toMatrixStarPolynomialEquiv R d g).injective.eq_iff

end MatrixIso

section OperatorTupleEvaluation

variable {R : Type*} [CommSemiring R] [StarRing R] {ν ℓ d g : ℕ}
  {A : Type*} [Semiring A] [StarRing A] [Algebra R A] [StarModule R A]

variable (R) in
/-- Rectangular operator-tuple evaluation $\mathrm{ev}_X^{\nu, \ell}$ applying
`PaperLib.FreeStarPoly.liftStarAlgHom R X` entrywise to `MatrixNCPoly R ν ℓ g`. -/
noncomputable def liftMatrixLinearMap (X : Fin g → A) :
    MatrixNCPoly R ν ℓ g →ₗ[R] Matrix (Fin ν) (Fin ℓ) A where
  toFun p := Matrix.of fun i j ↦ FreeStarPoly.liftStarAlgHom R X (p i j)
  map_add' p q := by ext i j; simp
  map_smul' c p := by ext i j; simp

variable (R) in
/-- Explicit formula unfolding `PaperLib.MatrixNCPoly.liftMatrixLinearMap`. -/
lemma liftMatrixLinearMap_def (X : Fin g → A) (p : MatrixNCPoly R ν ℓ g) :
    liftMatrixLinearMap R X p = Matrix.of fun i j ↦ FreeStarPoly.liftStarAlgHom R X (p i j) := by
  rfl

/-- Entrywise evaluation formula for `PaperLib.MatrixNCPoly.liftMatrixLinearMap`. -/
@[simp, grind =] lemma liftMatrixLinearMap_apply (X : Fin g → A) (p : MatrixNCPoly R ν ℓ g)
    (i : Fin ν) (j : Fin ℓ) :
    liftMatrixLinearMap R X p i j = FreeStarPoly.liftStarAlgHom R X (p i j) := by rfl

/-- Rectangular operator-tuple evaluation commutes with conjugate transposition:
$\mathrm{ev}_X^{\nu, \ell}(p^*) = (\mathrm{ev}_X^{\nu, \ell}(p))^*$. -/
@[simp, grind =]
lemma liftMatrixLinearMap_conjTranspose (X : Fin g → A) (p : MatrixNCPoly R ν ℓ g) :
    liftMatrixLinearMap R X pᴴ = (liftMatrixLinearMap R X p)ᴴ := by
  ext i j
  simp [map_star]

/-- Evaluating a tensor polynomial $M \otimes q$ via `PaperLib.MatrixNCPoly.liftMatrixLinearMap`
scales `PaperLib.FreeStarPoly.liftStarAlgHom R X q` by the entries of $M$. -/
@[simp, grind =]
lemma liftMatrixLinearMap_tensorPoly (X : Fin g → A) (M : Matrix (Fin ν) (Fin ℓ) R)
    (q : FreeStarPoly R g) :
    liftMatrixLinearMap R X (MatrixNCPoly.tensorPoly M q) =
      M.map fun c ↦ c • FreeStarPoly.liftStarAlgHom R X q := by
  ext i j
  simp

variable (R) in
/-- Square matrix $*$-algebra evaluation $\mathrm{ev}_X^{(d)} \coloneqq M_d(\mathrm{ev}_X)$ on
`MatrixNCPoly R d d g` into `Matrix (Fin d) (Fin d) A` for any tuple `X : Fin g → A`. -/
noncomputable def liftStarAlgHom (X : Fin g → A) :
    MatrixNCPoly R d d g →⋆ₐ[R] Matrix (Fin d) (Fin d) A :=
  StarAlgHom.mapMatrix (FreeStarPoly.liftStarAlgHom R X)

variable (R) in
/-- Explicit formula unfolding `PaperLib.MatrixNCPoly.liftStarAlgHom` to
`PaperLib.StarAlgHom.mapMatrix`. -/
lemma liftStarAlgHom_def (X : Fin g → A) :
    liftStarAlgHom (d := d) R X = StarAlgHom.mapMatrix (FreeStarPoly.liftStarAlgHom R X) := by
  rfl

/-- Entrywise evaluation formula for `PaperLib.MatrixNCPoly.liftStarAlgHom`. -/
@[simp, grind =]
lemma liftStarAlgHom_apply (X : Fin g → A) (p : MatrixNCPoly R d d g) (i j : Fin d) :
    liftStarAlgHom R X p i j = FreeStarPoly.liftStarAlgHom R X (p i j) := by rfl

/-- On square matrix polynomials, `PaperLib.MatrixNCPoly.liftStarAlgHom` agrees with
`PaperLib.MatrixNCPoly.liftMatrixLinearMap`. -/
lemma liftStarAlgHom_eq_liftMatrixLinearMap (X : Fin g → A) (p : MatrixNCPoly R d d g) :
    liftStarAlgHom R X p = liftMatrixLinearMap R X p := by rfl

/-- `PaperLib.MatrixNCPoly.liftStarAlgHom` sends a constant matrix polynomial `constMatrix M` to
`M.map (algebraMap R A)`. -/
@[simp, grind =]
lemma liftStarAlgHom_constMatrix (X : Fin g → A) (M : Matrix (Fin d) (Fin d) R) :
    liftStarAlgHom R X (MatrixNCPoly.constMatrix (g := g) M) = M.map (algebraMap R A) := by
  ext i j
  simp [Algebra.algebraMap_eq_smul_one]

/-- Square matrix $*$-algebra evaluation sends Hermitian matrix polynomials to Hermitian matrices
in `Matrix (Fin d) (Fin d) A`. -/
lemma isHermitian_liftStarAlgHom {p : MatrixNCPoly R d d g} (hp : p.IsHermitian)
    (X : Fin g → A) : (liftStarAlgHom R X p).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star,
    Matrix.star_eq_conjTranspose, hp.eq]

/-- Square matrix $*$-algebra evaluation sends Hermitian matrix polynomials to self-adjoint
elements of the matrix $*$-algebra `Matrix (Fin d) (Fin d) A`. -/
lemma isSelfAdjoint_liftStarAlgHom {p : MatrixNCPoly R d d g} (hp : p.IsHermitian)
    (X : Fin g → A) : IsSelfAdjoint (liftStarAlgHom R X p) := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
  exact isHermitian_liftStarAlgHom hp X

/-- When $A$ has trivial involution (`TrivialStar A`), `PaperLib.MatrixNCPoly.liftStarAlgHom`
sends Hermitian matrix polynomials to symmetric matrices over $A$. -/
lemma isSymm_liftStarAlgHom [TrivialStar A] {p : MatrixNCPoly R d d g} (hp : p.IsHermitian)
    (X : Fin g → A) : (liftStarAlgHom R X p).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_liftStarAlgHom hp X)

end OperatorTupleEvaluation

section KroneckerAndWitnesses

variable {R : Type*} [CommSemiring R] [StarRing R] {d g n : ℕ}

/-- Composing square matrix $*$-algebra evaluation `PaperLib.MatrixNCPoly.liftStarAlgHom` at
`X : Fin g → Matrix (Fin n) (Fin n) R` with the block-unblocking $*$-isomorphism
`PaperLib.Matrix.compStarAlgEquiv` recovers Kronecker-product matrix $*$-algebra evaluation
`MatrixNCPoly.evalStarAlgHom X`. -/
lemma compStarAlgEquiv_comp_liftStarAlgHom (X : Fin g → Matrix (Fin n) (Fin n) R) :
    (Matrix.compStarAlgEquiv (Fin d) (Fin n) R R).toStarAlgHom.comp (liftStarAlgHom R X) =
      MatrixNCPoly.evalStarAlgHom X := by
  ext p ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [FreeStarPoly.liftStarAlgHom_eq_eval]

/-- Pointwise Kronecker block-compatibility identity relating
`PaperLib.MatrixNCPoly.liftStarAlgHom` and `MatrixNCPoly.eval` via
`PaperLib.Matrix.compStarAlgEquiv`. -/
@[simp, grind =]
lemma compStarAlgEquiv_liftStarAlgHom_apply (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p : MatrixNCPoly R d d g) :
    Matrix.compStarAlgEquiv (Fin d) (Fin n) R R (liftStarAlgHom R X p) =
      MatrixNCPoly.eval X p := by
  simpa using DFunLike.congr_fun (compStarAlgEquiv_comp_liftStarAlgHom X) p

/-- There exist Hermitian matrix polynomials `p₁ p₂ : MatrixNCPoly ℤ 2 2 2` and a $2 \times 2$
integer matrix tuple `X : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ` whose matrix $*$-algebra evaluations
under `PaperLib.MatrixNCPoly.liftStarAlgHom ℤ X` do not commute. -/
theorem exists_int_two_by_two_liftStarAlgHom_mul_ne_comm :
    ∃ (p₁ p₂ : MatrixNCPoly ℤ 2 2 2) (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ),
      p₁.IsHermitian ∧ p₂.IsHermitian ∧
        liftStarAlgHom ℤ X p₁ * liftStarAlgHom ℤ X p₂ ≠
          liftStarAlgHom ℤ X p₂ * liftStarAlgHom ℤ X p₁ := by
  let q₁ : MatrixNCPoly ℤ 2 2 2 :=
    MatrixNCPoly.monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ))
      (FreeStarGen.wordX 0)
  let q₂ : MatrixNCPoly ℤ 2 2 2 :=
    MatrixNCPoly.monomialMatrix (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ))
      (FreeStarGen.wordX 1)
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun i ↦
    if i = 0 then
      Matrix.of fun r s ↦ if r = s then 0 else 1
    else
      Matrix.of fun r s ↦ if r = 0 ∧ s = 0 then 1 else 0
  have hsymm : ∀ q : MatrixNCPoly ℤ 2 2 2, (q + qᴴ).IsHermitian := fun q ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  refine ⟨q₁ + q₁ᴴ, q₂ + q₂ᴴ, X, hsymm q₁, hsymm q₂, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun (congr_fun (congr_fun h 0) 1) 0) 1
  simp [q₁, q₂, X, FreeStarPoly.liftStarAlgHom_eq_eval, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.single, Function.swap] at h01

/-- There exist two Hermitian matrix polynomials in `MatrixNCPoly ℤ 2 2 2` that do not commute. -/
theorem exists_int_two_by_two_isHermitian_mul_ne_comm :
    ∃ p₁ p₂ : MatrixNCPoly ℤ 2 2 2,
      p₁.IsHermitian ∧ p₂.IsHermitian ∧ p₁ * p₂ ≠ p₂ * p₁ := by
  rcases exists_int_two_by_two_liftStarAlgHom_mul_ne_comm with ⟨p₁, p₂, X, hp₁, hp₂, hne⟩
  exact ⟨p₁, p₂, hp₁, hp₂, fun h ↦ hne (by rw [← map_mul, ← map_mul, h])⟩

/-- There exists a matrix polynomial in `MatrixNCPoly ℤ 2 2 2` (namely $E_{0, 1} \otimes x_0$)
that is not Hermitian. -/
theorem exists_int_two_by_two_not_isHermitian :
    ∃ p : MatrixNCPoly ℤ 2 2 2, ¬ p.IsHermitian :=
  MatrixNCPoly.exists_int_not_isHermitian

end KroneckerAndWitnesses

end MatrixNCPoly

end MatrixStarEvaluation

end PaperLib
