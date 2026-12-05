module

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Binary Quartic Forms, Classical Invariants, and Matrix Actions

This module defines binary quartic forms $F(u, v) = a u^4 + b u^3 v + c u^2 v^2 + d u v^3 + e v^4$
over a ring or commutative ring as `PaperLib.BinaryQuarticForm R`, bridges them to univariate
quartic polynomials (`Polynomial.quarticPoly`) and homogeneous degree-$4$ bivariate polynomials
(`MvPolynomial (Fin 2) R`), develops their classical invariants `invI`, `invJ`, and discriminant
`disc` (including the root-factorization formula and comparison with `Polynomial.discr`), and
establishes covariance under the right substitution action of $2 \times 2$ matrices and
`GL (Fin 2) ℤ`-equivalence.

## Main definitions

- `PaperLib.BinaryQuarticForm`, `PaperLib.BinaryQuarticForm.equivProd`,
  `PaperLib.BinaryQuarticForm.addEquivProd`, `PaperLib.BinaryQuarticForm.map`
- `PaperLib.BinaryQuarticForm.eval`, `PaperLib.BinaryQuarticForm.toPoly`,
  `PaperLib.BinaryQuarticForm.toHomogeneousPoly`
- `PaperLib.BinaryQuarticForm.invI`, `PaperLib.BinaryQuarticForm.invJ`,
  `PaperLib.BinaryQuarticForm.disc`, `PaperLib.BinaryQuarticForm.ofLinearFactors`
- `PaperLib.BinaryQuarticForm.actMatrix`, `PaperLib.BinaryQuarticForm.IsGL2ZEquiv`

## Main results

- `PaperLib.BinaryQuarticForm.isHomogeneous_toHomogeneousPoly`,
  `PaperLib.BinaryQuarticForm.eval_toHomogeneousPoly`
- `PaperLib.BinaryQuarticForm.twenty_seven_mul_disc`,
  `PaperLib.BinaryQuarticForm.disc_eq_quarticPolyDisc`,
  `PaperLib.BinaryQuarticForm.disc_eq_toPoly_discr`,
  `PaperLib.BinaryQuarticForm.eval_ofLinearFactors`,
  `PaperLib.BinaryQuarticForm.disc_of_linearFactors`,
  `PaperLib.BinaryQuarticForm.disc_of_monic_linearFactors`
- `PaperLib.BinaryQuarticForm.eval_actMatrix`,
  `PaperLib.BinaryQuarticForm.eval_actMatrix_adjugate`,
  `PaperLib.BinaryQuarticForm.actMatrix_one`, `PaperLib.BinaryQuarticForm.actMatrix_mul`,
  `PaperLib.BinaryQuarticForm.invI_actMatrix`, `PaperLib.BinaryQuarticForm.invJ_actMatrix`,
  `PaperLib.BinaryQuarticForm.disc_actMatrix`, `PaperLib.BinaryQuarticForm.disc_actMatrix_gl`,
  `PaperLib.BinaryQuarticForm.IsGL2ZEquiv.disc_eq`

## References

- M. Bhargava & A. Shankar (2015), *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Annals of Mathematics
  (doi:10.4007/annals.2015.181.1.3).
- J. P. S. Kung & G.-C. Rota (1984), *The invariant theory of binary forms*, Bulletin of the
  American Mathematical Society (doi:10.1090/s0273-0979-1984-15188-7).
- H. Cohen (1993), *A Course in Computational Algebraic Number Theory*, Springer
  (doi:10.1007/978-3-662-02945-9).
- J.-H. Evertse & K. Győry (2015), *Unit Equations in Diophantine Number Theory*, Cambridge
  University Press (doi:10.1017/cbo9781316160749).
-/

public section

open Matrix Polynomial

namespace PaperLib

/-- A binary quartic form $F(u, v) = a u^4 + b u^3 v + c u^2 v^2 + d u v^3 + e v^4$ over `R`,
recorded by its five coefficients `(a, b, c, d, e)`. -/
@[ext]
structure BinaryQuarticForm (R : Type*) where
  /-- The coefficient of $u^4$. -/
  a : R
  /-- The coefficient of $u^3 v$. -/
  b : R
  /-- The coefficient of $u^2 v^2$. -/
  c : R
  /-- The coefficient of $u v^3$. -/
  d : R
  /-- The coefficient of $v^4$. -/
  e : R
  deriving DecidableEq

namespace BinaryQuarticForm

/-! ### Coefficient equivalence and algebraic instances -/

/-- The equivalence identifying a binary quartic form with its $5$-tuple of coefficients
`(a, b, c, d, e)`. -/
@[expose, simps]
def equivProd {R : Type*} : BinaryQuarticForm R ≃ R × R × R × R × R where
  toFun F := (F.a, F.b, F.c, F.d, F.e)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

/-- The zero binary quartic form has all five coefficients equal to zero. -/
instance instZero {R : Type*} [Zero R] : Zero (BinaryQuarticForm R) where
  zero := ⟨0, 0, 0, 0, 0⟩

/-- Coefficientwise addition of binary quartic forms. -/
instance instAdd {R : Type*} [Add R] : Add (BinaryQuarticForm R) where
  add F G := ⟨F.a + G.a, F.b + G.b, F.c + G.c, F.d + G.d, F.e + G.e⟩

/-- Coefficientwise negation of binary quartic forms. -/
instance instNeg {R : Type*} [Neg R] : Neg (BinaryQuarticForm R) where
  neg F := ⟨-F.a, -F.b, -F.c, -F.d, -F.e⟩

/-- Coefficientwise subtraction of binary quartic forms. -/
instance instSub {R : Type*} [Sub R] : Sub (BinaryQuarticForm R) where
  sub F G := ⟨F.a - G.a, F.b - G.b, F.c - G.c, F.d - G.d, F.e - G.e⟩

/-- Coefficientwise scalar multiplication on binary quartic forms. -/
instance instSMul {S R : Type*} [SMul S R] : SMul S (BinaryQuarticForm R) where
  smul s F := ⟨s • F.a, s • F.b, s • F.c, s • F.d, s • F.e⟩

/-- Binary quartic forms over an additive commutative monoid form an additive commutative monoid. -/
instance instAddCommMonoid {R : Type*} [AddCommMonoid R] :
    AddCommMonoid (BinaryQuarticForm R) :=
  Function.Injective.addCommMonoid equivProd equivProd.injective rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Binary quartic forms over an additive commutative group form an additive commutative group. -/
instance instAddCommGroup {R : Type*} [AddCommGroup R] :
    AddCommGroup (BinaryQuarticForm R) :=
  Function.Injective.addCommGroup equivProd equivProd.injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The additive coefficient equivalence transporting the `S`-module structure to
`BinaryQuarticForm R`. -/
@[expose, simps!]
def addEquivProd {R : Type*} [AddCommMonoid R] :
    BinaryQuarticForm R ≃+ R × R × R × R × R :=
  { equivProd with map_add' := fun _ _ ↦ rfl }

/-- An `S`-module structure on `R` induces a coefficientwise `S`-module structure on
`BinaryQuarticForm R`. -/
instance instModule {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (BinaryQuarticForm R) :=
  Function.Injective.module S (addEquivProd (R := R)).toAddMonoidHom
    equivProd.injective (fun _ _ ↦ rfl)

section CoeffOps

@[simp, grind =] theorem zero_a {R : Type*} [Zero R] : (0 : BinaryQuarticForm R).a = 0 := rfl

@[simp, grind =] theorem zero_b {R : Type*} [Zero R] : (0 : BinaryQuarticForm R).b = 0 := rfl

@[simp, grind =] theorem zero_c {R : Type*} [Zero R] : (0 : BinaryQuarticForm R).c = 0 := rfl

@[simp, grind =] theorem zero_d {R : Type*} [Zero R] : (0 : BinaryQuarticForm R).d = 0 := rfl

@[simp, grind =] theorem zero_e {R : Type*} [Zero R] : (0 : BinaryQuarticForm R).e = 0 := rfl

section Add

variable {R : Type*} [Add R]

@[simp, grind =] theorem add_a (F G : BinaryQuarticForm R) : (F + G).a = F.a + G.a := rfl

@[simp, grind =] theorem add_b (F G : BinaryQuarticForm R) : (F + G).b = F.b + G.b := rfl

@[simp, grind =] theorem add_c (F G : BinaryQuarticForm R) : (F + G).c = F.c + G.c := rfl

@[simp, grind =] theorem add_d (F G : BinaryQuarticForm R) : (F + G).d = F.d + G.d := rfl

@[simp, grind =] theorem add_e (F G : BinaryQuarticForm R) : (F + G).e = F.e + G.e := rfl

end Add

section Neg

variable {R : Type*} [Neg R]

@[simp, grind =] theorem neg_a (F : BinaryQuarticForm R) : (-F).a = -F.a := rfl

@[simp, grind =] theorem neg_b (F : BinaryQuarticForm R) : (-F).b = -F.b := rfl

@[simp, grind =] theorem neg_c (F : BinaryQuarticForm R) : (-F).c = -F.c := rfl

@[simp, grind =] theorem neg_d (F : BinaryQuarticForm R) : (-F).d = -F.d := rfl

@[simp, grind =] theorem neg_e (F : BinaryQuarticForm R) : (-F).e = -F.e := rfl

end Neg

section Sub

variable {R : Type*} [Sub R]

@[simp, grind =] theorem sub_a (F G : BinaryQuarticForm R) : (F - G).a = F.a - G.a := rfl

@[simp, grind =] theorem sub_b (F G : BinaryQuarticForm R) : (F - G).b = F.b - G.b := rfl

@[simp, grind =] theorem sub_c (F G : BinaryQuarticForm R) : (F - G).c = F.c - G.c := rfl

@[simp, grind =] theorem sub_d (F G : BinaryQuarticForm R) : (F - G).d = F.d - G.d := rfl

@[simp, grind =] theorem sub_e (F G : BinaryQuarticForm R) : (F - G).e = F.e - G.e := rfl

end Sub

section SMul

variable {S R : Type*} [SMul S R]

@[simp, grind =] theorem smul_a (s : S) (F : BinaryQuarticForm R) : (s • F).a = s • F.a := rfl

@[simp, grind =] theorem smul_b (s : S) (F : BinaryQuarticForm R) : (s • F).b = s • F.b := rfl

@[simp, grind =] theorem smul_c (s : S) (F : BinaryQuarticForm R) : (s • F).c = s • F.c := rfl

@[simp, grind =] theorem smul_d (s : S) (F : BinaryQuarticForm R) : (s • F).d = s • F.d := rfl

@[simp, grind =] theorem smul_e (s : S) (F : BinaryQuarticForm R) : (s • F).e = s • F.e := rfl

end SMul

end CoeffOps

section Map

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- Push forward the coefficients of a binary quartic form along a ring homomorphism
`φ : R →+* S`. -/
def map (φ : R →+* S) (F : BinaryQuarticForm R) : BinaryQuarticForm S :=
  ⟨φ F.a, φ F.b, φ F.c, φ F.d, φ F.e⟩

/-- Definitional formula for `BinaryQuarticForm.map`. -/
theorem map_def (φ : R →+* S) (F : BinaryQuarticForm R) :
    F.map φ = ⟨φ F.a, φ F.b, φ F.c, φ F.d, φ F.e⟩ := by rfl

@[simp, grind =] theorem map_a (φ : R →+* S) (F : BinaryQuarticForm R) :
    (F.map φ).a = φ F.a := by rfl

@[simp, grind =] theorem map_b (φ : R →+* S) (F : BinaryQuarticForm R) :
    (F.map φ).b = φ F.b := by rfl

@[simp, grind =] theorem map_c (φ : R →+* S) (F : BinaryQuarticForm R) :
    (F.map φ).c = φ F.c := by rfl

@[simp, grind =] theorem map_d (φ : R →+* S) (F : BinaryQuarticForm R) :
    (F.map φ).d = φ F.d := by rfl

@[simp, grind =] theorem map_e (φ : R →+* S) (F : BinaryQuarticForm R) :
    (F.map φ).e = φ F.e := by rfl

@[simp] theorem map_id (F : BinaryQuarticForm R) : F.map (RingHom.id R) = F := by rfl

@[simp] theorem map_map (φ : R →+* S) (ψ : S →+* T) (F : BinaryQuarticForm R) :
    (F.map φ).map ψ = F.map (ψ.comp φ) := by rfl

@[simp] theorem map_zero (φ : R →+* S) : (0 : BinaryQuarticForm R).map φ = 0 := by
  ext <;> simp

@[simp] theorem map_add (φ : R →+* S) (F G : BinaryQuarticForm R) :
    (F + G).map φ = F.map φ + G.map φ := by
  ext <;> simp

@[simp] theorem map_smul (φ : R →+* S) (r : R) (F : BinaryQuarticForm R) :
    (r • F).map φ = φ r • F.map φ := by
  ext <;> simp

end Map

/-! ### Evaluation, univariate polynomial, and homogeneous polynomial -/

section EvalSemiring

variable {R : Type*} [Semiring R]

/-- Evaluate the binary quartic form `F = ⟨a, b, c, d, e⟩` at `(u, v)`, yielding
$a u^4 + b u^3 v + c u^2 v^2 + d u v^3 + e v^4$. -/
def eval (F : BinaryQuarticForm R) (u v : R) : R :=
  F.a * u ^ 4 + F.b * u ^ 3 * v + F.c * u ^ 2 * v ^ 2 + F.d * u * v ^ 3 + F.e * v ^ 4

/-- Definitional formula for `BinaryQuarticForm.eval`. -/
theorem eval_def (F : BinaryQuarticForm R) (u v : R) :
    F.eval u v =
      F.a * u ^ 4 + F.b * u ^ 3 * v + F.c * u ^ 2 * v ^ 2 + F.d * u * v ^ 3 + F.e * v ^ 4 := by rfl

@[simp, grind =] theorem eval_mk (a b c d e u v : R) :
    (⟨a, b, c, d, e⟩ : BinaryQuarticForm R).eval u v =
      a * u ^ 4 + b * u ^ 3 * v + c * u ^ 2 * v ^ 2 + d * u * v ^ 3 + e * v ^ 4 := by rfl

@[simp, grind =] theorem eval_zero_right (F : BinaryQuarticForm R) (u : R) :
    F.eval u 0 = F.a * u ^ 4 := by simp [eval_def]

/-- Evaluating a binary quartic form at `(1, 0)` extracts its leading coefficient `a`. -/
@[grind =] theorem eval_one_zero (F : BinaryQuarticForm R) : F.eval 1 0 = F.a := by
  simp [eval_def]

@[simp, grind =] theorem eval_zero_one (F : BinaryQuarticForm R) : F.eval 0 1 = F.e := by
  simp [eval_def]

@[simp, grind =] theorem eval_zero_form (u v : R) : (0 : BinaryQuarticForm R).eval u v = 0 := by
  simp [eval_def]

@[simp, grind =] theorem eval_add (F G : BinaryQuarticForm R) (u v : R) :
    (F + G).eval u v = F.eval u v + G.eval u v := by
  simp only [eval_def, add_a, add_b, add_c, add_d, add_e, add_mul]; abel

@[simp, grind =] theorem eval_smul_form (r : R) (F : BinaryQuarticForm R) (u v : R) :
    (r • F).eval u v = r * F.eval u v := by
  simp only [eval_def, smul_a, smul_b, smul_c, smul_d, smul_e, smul_eq_mul, mul_add, mul_assoc]

@[simp] theorem eval_map {S : Type*} [Semiring S] (φ : R →+* S) (F : BinaryQuarticForm R)
    (u v : R) : (F.map φ).eval (φ u) (φ v) = φ (F.eval u v) := by simp [eval_def]

end EvalSemiring

section EvalRing

variable {R : Type*} [Ring R]

@[simp, grind =] theorem eval_neg_form (F : BinaryQuarticForm R) (u v : R) :
    (-F).eval u v = -F.eval u v := by
  simp only [eval_def, neg_a, neg_b, neg_c, neg_d, neg_e, neg_mul]; abel

/-- The dehomogenized univariate polynomial $F(X, 1) = a X^4 + b X^3 + c X^2 + d X + e \in R[X]$. -/
noncomputable def toPoly (F : BinaryQuarticForm R) : R[X] :=
  Polynomial.quarticPoly F.a F.b F.c F.d F.e

/-- Definitional formula for `BinaryQuarticForm.toPoly`. -/
theorem toPoly_def (F : BinaryQuarticForm R) :
    F.toPoly = Polynomial.quarticPoly F.a F.b F.c F.d F.e := by rfl

@[simp, grind =] theorem coeff_toPoly_four (F : BinaryQuarticForm R) : F.toPoly.coeff 4 = F.a := by
  rw [toPoly_def, Polynomial.coeff_quarticPoly_four]

@[simp, grind =] theorem coeff_toPoly_three (F : BinaryQuarticForm R) : F.toPoly.coeff 3 = F.b := by
  rw [toPoly_def, Polynomial.coeff_quarticPoly_three]

@[simp, grind =] theorem coeff_toPoly_two (F : BinaryQuarticForm R) : F.toPoly.coeff 2 = F.c := by
  rw [toPoly_def, Polynomial.coeff_quarticPoly_two]

@[simp, grind =] theorem coeff_toPoly_one (F : BinaryQuarticForm R) : F.toPoly.coeff 1 = F.d := by
  rw [toPoly_def, Polynomial.coeff_quarticPoly_one]

@[simp, grind =] theorem coeff_toPoly_zero (F : BinaryQuarticForm R) : F.toPoly.coeff 0 = F.e := by
  rw [toPoly_def, Polynomial.coeff_quarticPoly_zero]

/-- All coefficients of `F.toPoly` in degrees strictly greater than $4$ vanish. -/
theorem coeff_toPoly_of_gt {n : ℕ} (hn : 4 < n) (F : BinaryQuarticForm R) :
    F.toPoly.coeff n = 0 :=
  Polynomial.coeff_quarticPoly_of_gt hn F.a F.b F.c F.d F.e

/-- The natural degree of `F.toPoly` is at most $4$. -/
theorem natDegree_toPoly_le (F : BinaryQuarticForm R) : F.toPoly.natDegree ≤ 4 :=
  Polynomial.natDegree_quarticPoly_le F.a F.b F.c F.d F.e

/-- When `F.a ≠ 0`, `F.toPoly` has natural degree $4$. -/
theorem natDegree_toPoly_of_a_ne_zero {F : BinaryQuarticForm R} (ha : F.a ≠ 0) :
    F.toPoly.natDegree = 4 :=
  Polynomial.natDegree_quarticPoly_of_ne_zero ha F.b F.c F.d F.e

/-- When `F.a = 1`, the dehomogenized polynomial `F.toPoly` is monic. -/
theorem monic_toPoly_of_a_eq_one {F : BinaryQuarticForm R} (ha : F.a = 1) : F.toPoly.Monic := by
  rw [toPoly_def, ha]; exact Polynomial.monic_quarticPoly_one F.b F.c F.d F.e

/-- Over any ring $R$, a binary quartic form `F` with `F.a ≠ 0` has monic dehomogenized
polynomial `F.toPoly` if and only if `F.a = 1`. -/
theorem monic_toPoly_iff {F : BinaryQuarticForm R} (ha : F.a ≠ 0) :
    F.toPoly.Monic ↔ F.a = 1 := by
  refine ⟨fun h ↦ ?_, monic_toPoly_of_a_eq_one⟩
  have hlead : F.toPoly.leadingCoeff = 1 := h
  rw [Polynomial.leadingCoeff, natDegree_toPoly_of_a_ne_zero ha, coeff_toPoly_four] at hlead
  exact hlead

end EvalRing

section EvalCommRing

variable {R : Type*} [CommRing R]

@[simp] theorem eval_neg (F : BinaryQuarticForm R) (u v : R) :
    F.eval (-u) (-v) = F.eval u v := by
  simp only [eval_def]
  ring

/-- Degree-$4$ homogeneity of `BinaryQuarticForm.eval` in `(u, v)`. -/
theorem eval_smul_args (F : BinaryQuarticForm R) (t u v : R) :
    F.eval (t * u) (t * v) = t ^ 4 * F.eval u v := by
  simp only [eval_def]
  ring

/-- Evaluating `F.toPoly` at `u` agrees with `F.eval u 1`. -/
@[simp, grind =] theorem eval_toPoly (F : BinaryQuarticForm R) (u : R) :
    F.toPoly.eval u = F.eval u 1 := by
  rw [toPoly_def, Polynomial.quarticPoly_def, eval_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]

/-- The homogeneous degree-$4$ bivariate polynomial
$a X_0^4 + b X_0^3 X_1 + c X_0^2 X_1^2 + d X_0 X_1^3 + e X_1^4 \in R[X_0, X_1]$ associated to
`F`. -/
noncomputable def toHomogeneousPoly (F : BinaryQuarticForm R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.C F.a * MvPolynomial.X 0 ^ 4 +
    MvPolynomial.C F.b * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
    MvPolynomial.C F.c * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C F.d * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
    MvPolynomial.C F.e * MvPolynomial.X 1 ^ 4

/-- Definitional formula for `BinaryQuarticForm.toHomogeneousPoly`. -/
theorem toHomogeneousPoly_def (F : BinaryQuarticForm R) :
    F.toHomogeneousPoly =
      MvPolynomial.C F.a * MvPolynomial.X 0 ^ 4 +
        MvPolynomial.C F.b * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
        MvPolynomial.C F.c * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C F.d * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.C F.e * MvPolynomial.X 1 ^ 4 := by rfl

/-- The bivariate polynomial `F.toHomogeneousPoly` is homogeneous of degree $4$. -/
theorem isHomogeneous_toHomogeneousPoly (F : BinaryQuarticForm R) :
    F.toHomogeneousPoly.IsHomogeneous 4 := by
  rw [toHomogeneousPoly_def]
  have hX0 : MvPolynomial.IsHomogeneous (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) 1 :=
    MvPolynomial.isHomogeneous_X R 0
  have hX1 : MvPolynomial.IsHomogeneous (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) 1 :=
    MvPolynomial.isHomogeneous_X R 1
  have h0 : (MvPolynomial.C F.a * MvPolynomial.X (0 : Fin 2) ^ 4).IsHomogeneous 4 := by
    simpa using (hX0.pow 4).C_mul F.a
  have h1 :
      (MvPolynomial.C F.b * MvPolynomial.X (0 : Fin 2) ^ 3 * MvPolynomial.X 1).IsHomogeneous 4 := by
    simpa using ((hX0.pow 3).C_mul F.b).mul hX1
  have h2 :
      (MvPolynomial.C F.c * MvPolynomial.X (0 : Fin 2) ^ 2 *
        MvPolynomial.X 1 ^ 2).IsHomogeneous 4 := by
    simpa using ((hX0.pow 2).C_mul F.c).mul (hX1.pow 2)
  have h3 :
      (MvPolynomial.C F.d * MvPolynomial.X (0 : Fin 2) *
        MvPolynomial.X 1 ^ 3).IsHomogeneous 4 := by
    simpa using (hX0.C_mul F.d).mul (hX1.pow 3)
  have h4 : (MvPolynomial.C F.e * MvPolynomial.X (1 : Fin 2) ^ 4).IsHomogeneous 4 := by
    simpa using (hX1.pow 4).C_mul F.e
  exact (((h0.add h1).add h2).add h3).add h4

/-- Evaluating `F.toHomogeneousPoly` at `![u, v]` recovers `F.eval u v`. -/
@[simp, grind =] theorem eval_toHomogeneousPoly (F : BinaryQuarticForm R) (u v : R) :
    MvPolynomial.eval ![u, v] F.toHomogeneousPoly = F.eval u v := by
  rw [toHomogeneousPoly_def, eval_def]
  simp [MvPolynomial.eval_C, MvPolynomial.eval_X]

end EvalCommRing

/-! ### Classical invariants, discriminant, and root factorization -/

section DiscriminantRing

variable {R : Type*} [Ring R]

/-- The classical degree-$2$, weight-$4$ invariant $I(F) = 12 a e - 3 b d + c^2$. -/
def invI (F : BinaryQuarticForm R) : R :=
  Polynomial.quarticI F.a F.b F.c F.d F.e

/-- Definitional formula for `BinaryQuarticForm.invI`. -/
theorem invI_def (F : BinaryQuarticForm R) :
    F.invI = Polynomial.quarticI F.a F.b F.c F.d F.e := by rfl

/-- The classical degree-$3$, weight-$6$ invariant
$J(F) = 72 a c e + 9 b c d - 27 a d^2 - 27 b^2 e - 2 c^3$. -/
def invJ (F : BinaryQuarticForm R) : R :=
  Polynomial.quarticJ F.a F.b F.c F.d F.e

/-- Definitional formula for `BinaryQuarticForm.invJ`. -/
theorem invJ_def (F : BinaryQuarticForm R) :
    F.invJ = Polynomial.quarticJ F.a F.b F.c F.d F.e := by rfl

/-- The classical homogeneous degree-$6$, weight-$12$ discriminant of a binary quartic form. -/
def disc (F : BinaryQuarticForm R) : R :=
  Polynomial.quarticDisc F.a F.b F.c F.d F.e

/-- Definitional formula for `BinaryQuarticForm.disc`. -/
theorem disc_def (F : BinaryQuarticForm R) :
    F.disc = Polynomial.quarticDisc F.a F.b F.c F.d F.e := by rfl

/-- The binary quartic discriminant agrees with `Polynomial.quarticPolyDisc` of `F.toPoly`. -/
theorem disc_eq_quarticPolyDisc (F : BinaryQuarticForm R) :
    F.disc = F.toPoly.quarticPolyDisc := by
  rw [disc_def, toPoly_def, Polynomial.quarticPolyDisc_quarticPoly]

end DiscriminantRing

section DiscriminantCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The fundamental quartic syzygy $27 \Delta(F) = 4 I(F)^3 - J(F)^2$. -/
theorem twenty_seven_mul_disc (F : BinaryQuarticForm R) :
    27 * F.disc = 4 * F.invI ^ 3 - F.invJ ^ 2 :=
  Polynomial.twenty_seven_mul_quarticDisc F.a F.b F.c F.d F.e

@[simp] theorem invI_neg (F : BinaryQuarticForm R) : (-F).invI = F.invI :=
  Polynomial.quarticI_neg F.a F.b F.c F.d F.e

@[simp] theorem invJ_neg (F : BinaryQuarticForm R) : (-F).invJ = -F.invJ :=
  Polynomial.quarticJ_neg F.a F.b F.c F.d F.e

@[simp] theorem disc_neg (F : BinaryQuarticForm R) : (-F).disc = F.disc :=
  Polynomial.quarticDisc_neg F.a F.b F.c F.d F.e

/-- Scaling a binary quartic form by `r` scales `invI` by `r ^ 2`. -/
theorem invI_smul (r : R) (F : BinaryQuarticForm R) : (r • F).invI = r ^ 2 * F.invI :=
  Polynomial.quarticI_mul_left r F.a F.b F.c F.d F.e

/-- Scaling a binary quartic form by `r` scales `invJ` by `r ^ 3`. -/
theorem invJ_smul (r : R) (F : BinaryQuarticForm R) : (r • F).invJ = r ^ 3 * F.invJ :=
  Polynomial.quarticJ_mul_left r F.a F.b F.c F.d F.e

/-- Scaling a binary quartic form by `r` scales `disc` by `r ^ 6`. -/
theorem disc_smul (r : R) (F : BinaryQuarticForm R) : (r • F).disc = r ^ 6 * F.disc :=
  Polynomial.quarticDisc_mul_left r F.a F.b F.c F.d F.e

@[simp] theorem invI_map (φ : R →+* S) (F : BinaryQuarticForm R) : (F.map φ).invI = φ F.invI :=
  (Polynomial.map_quarticI φ F.a F.b F.c F.d F.e).symm

@[simp] theorem invJ_map (φ : R →+* S) (F : BinaryQuarticForm R) : (F.map φ).invJ = φ F.invJ :=
  (Polynomial.map_quarticJ φ F.a F.b F.c F.d F.e).symm

@[simp] theorem disc_map (φ : R →+* S) (F : BinaryQuarticForm R) : (F.map φ).disc = φ F.disc :=
  (Polynomial.map_quarticDisc φ F.a F.b F.c F.d F.e).symm

/-- For a monic binary quartic form (`F.a = 1`), `F.disc` equals Mathlib's resultant discriminant
`F.toPoly.discr`. -/
theorem disc_eq_toPoly_discr {F : BinaryQuarticForm R} (ha : F.a = 1) :
    F.disc = F.toPoly.discr := by
  nontriviality R
  have hmonic : F.toPoly.Monic := monic_toPoly_of_a_eq_one ha
  have hdeg : F.toPoly.natDegree = 4 := natDegree_toPoly_of_a_ne_zero (ha.symm ▸ one_ne_zero)
  rw [hmonic.discr_of_natDegree_eq_four hdeg, coeff_toPoly_three, coeff_toPoly_two,
    coeff_toPoly_one, coeff_toPoly_zero, disc_def, Polynomial.quarticDisc_def, ha]
  ring

/-- The binary quartic form $\prod_{i=1}^4 (\alpha_i u - \beta_i v)$ built from four linear
factors over `R`. -/
def ofLinearFactors (α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : R) : BinaryQuarticForm R where
  a := α₁ * α₂ * α₃ * α₄
  b := -(α₁ * α₂ * α₃ * β₄ + α₁ * α₂ * β₃ * α₄ + α₁ * β₂ * α₃ * α₄ + β₁ * α₂ * α₃ * α₄)
  c := α₁ * α₂ * β₃ * β₄ + α₁ * β₂ * α₃ * β₄ + α₁ * β₂ * β₃ * α₄ +
    β₁ * α₂ * α₃ * β₄ + β₁ * α₂ * β₃ * α₄ + β₁ * β₂ * α₃ * α₄
  d := -(α₁ * β₂ * β₃ * β₄ + β₁ * α₂ * β₃ * β₄ + β₁ * β₂ * α₃ * β₄ + β₁ * β₂ * β₃ * α₄)
  e := β₁ * β₂ * β₃ * β₄

/-- Definitional formula for `BinaryQuarticForm.ofLinearFactors`. -/
theorem ofLinearFactors_def (α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : R) :
    ofLinearFactors α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ =
      ⟨α₁ * α₂ * α₃ * α₄,
       -(α₁ * α₂ * α₃ * β₄ + α₁ * α₂ * β₃ * α₄ + α₁ * β₂ * α₃ * α₄ + β₁ * α₂ * α₃ * α₄),
       α₁ * α₂ * β₃ * β₄ + α₁ * β₂ * α₃ * β₄ + α₁ * β₂ * β₃ * α₄ +
         β₁ * α₂ * α₃ * β₄ + β₁ * α₂ * β₃ * α₄ + β₁ * β₂ * α₃ * α₄,
       -(α₁ * β₂ * β₃ * β₄ + β₁ * α₂ * β₃ * β₄ + β₁ * β₂ * α₃ * β₄ + β₁ * β₂ * β₃ * α₄),
       β₁ * β₂ * β₃ * β₄⟩ := by rfl

/-- Evaluating `ofLinearFactors α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄` at `(u, v)` equals the product
$\prod_{i=1}^4 (\alpha_i u - \beta_i v)$. -/
@[simp, grind =] theorem eval_ofLinearFactors (α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ u v : R) :
    (ofLinearFactors α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄).eval u v =
      (α₁ * u - β₁ * v) * (α₂ * u - β₂ * v) * (α₃ * u - β₃ * v) * (α₄ * u - β₄ * v) := by
  rw [ofLinearFactors_def, eval_mk]
  ring

/-- Projective root-factorization formula for the quartic discriminant: if $F(u, v) =
\prod_{i=1}^4 (\alpha_i u - \beta_i v)$, then
$\Delta(F) = \prod_{1 \le i < j \le 4} (\alpha_i \beta_j - \alpha_j \beta_i)^2$. -/
theorem disc_of_linearFactors (α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : R) :
    (ofLinearFactors α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄).disc =
      ((α₁ * β₂ - α₂ * β₁) * (α₁ * β₃ - α₃ * β₁) * (α₁ * β₄ - α₄ * β₁) *
        (α₂ * β₃ - α₃ * β₂) * (α₂ * β₄ - α₄ * β₂) * (α₃ * β₄ - α₄ * β₃)) ^ 2 := by
  rw [disc_def, ofLinearFactors_def, Polynomial.quarticDisc_def]
  ring

/-- Monic root-factorization specialization: for $F(u, v) = \prod_{i=1}^4 (u - r_i v)$,
$\Delta(F) = \prod_{1 \le i < j \le 4} (r_i - r_j)^2$. -/
theorem disc_of_monic_linearFactors (r₁ r₂ r₃ r₄ : R) :
    (ofLinearFactors 1 r₁ 1 r₂ 1 r₃ 1 r₄).disc =
      ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2 := by
  rw [disc_of_linearFactors]
  ring

end DiscriminantCommRing

/-! ### Matrix substitution action and `GL (Fin 2) ℤ`-equivalence -/

section MatrixAction

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Right substitution action of a $2 \times 2$ matrix $A$ on a binary quartic form `F`,
characterized by $(F \cdot A)(u, v) = F(A_{00} u + A_{01} v, A_{10} u + A_{11} v)$. -/
def actMatrix (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) : BinaryQuarticForm R where
  a := F.a * A 0 0 ^ 4 + F.b * A 0 0 ^ 3 * A 1 0 + F.c * A 0 0 ^ 2 * A 1 0 ^ 2 +
    F.d * A 0 0 * A 1 0 ^ 3 + F.e * A 1 0 ^ 4
  b := 4 * F.a * A 0 0 ^ 3 * A 0 1 +
    F.b * A 0 0 ^ 2 * (3 * A 0 1 * A 1 0 + A 0 0 * A 1 1) +
    2 * F.c * A 0 0 * A 1 0 * (A 0 1 * A 1 0 + A 0 0 * A 1 1) +
    F.d * A 1 0 ^ 2 * (A 0 1 * A 1 0 + 3 * A 0 0 * A 1 1) +
    4 * F.e * A 1 0 ^ 3 * A 1 1
  c := 6 * F.a * A 0 0 ^ 2 * A 0 1 ^ 2 +
    3 * F.b * A 0 0 * A 0 1 * (A 0 1 * A 1 0 + A 0 0 * A 1 1) +
    F.c * (A 0 1 ^ 2 * A 1 0 ^ 2 + 4 * A 0 0 * A 0 1 * A 1 0 * A 1 1 + A 0 0 ^ 2 * A 1 1 ^ 2) +
    3 * F.d * A 1 0 * A 1 1 * (A 0 1 * A 1 0 + A 0 0 * A 1 1) +
    6 * F.e * A 1 0 ^ 2 * A 1 1 ^ 2
  d := 4 * F.a * A 0 0 * A 0 1 ^ 3 +
    F.b * A 0 1 ^ 2 * (A 0 1 * A 1 0 + 3 * A 0 0 * A 1 1) +
    2 * F.c * A 0 1 * A 1 1 * (A 0 1 * A 1 0 + A 0 0 * A 1 1) +
    F.d * A 1 1 ^ 2 * (3 * A 0 1 * A 1 0 + A 0 0 * A 1 1) +
    4 * F.e * A 1 0 * A 1 1 ^ 3
  e := F.a * A 0 1 ^ 4 + F.b * A 0 1 ^ 3 * A 1 1 + F.c * A 0 1 ^ 2 * A 1 1 ^ 2 +
    F.d * A 0 1 * A 1 1 ^ 3 + F.e * A 1 1 ^ 4

/-- Definitional formula for the `u ^ 4` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_a (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).a =
      F.a * A 0 0 ^ 4 + F.b * A 0 0 ^ 3 * A 1 0 + F.c * A 0 0 ^ 2 * A 1 0 ^ 2 +
        F.d * A 0 0 * A 1 0 ^ 3 + F.e * A 1 0 ^ 4 := by rfl

/-- Definitional formula for the `u ^ 3 * v` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_b (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).b =
      4 * F.a * A 0 0 ^ 3 * A 0 1 +
        F.b * A 0 0 ^ 2 * (3 * A 0 1 * A 1 0 + A 0 0 * A 1 1) +
        2 * F.c * A 0 0 * A 1 0 * (A 0 1 * A 1 0 + A 0 0 * A 1 1) +
        F.d * A 1 0 ^ 2 * (A 0 1 * A 1 0 + 3 * A 0 0 * A 1 1) +
        4 * F.e * A 1 0 ^ 3 * A 1 1 := by rfl

/-- Definitional formula for the `u ^ 2 * v ^ 2` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_c (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).c =
      6 * F.a * A 0 0 ^ 2 * A 0 1 ^ 2 +
        3 * F.b * A 0 0 * A 0 1 * (A 0 1 * A 1 0 + A 0 0 * A 1 1) +
        F.c * (A 0 1 ^ 2 * A 1 0 ^ 2 + 4 * A 0 0 * A 0 1 * A 1 0 * A 1 1 + A 0 0 ^ 2 * A 1 1 ^ 2) +
        3 * F.d * A 1 0 * A 1 1 * (A 0 1 * A 1 0 + A 0 0 * A 1 1) +
        6 * F.e * A 1 0 ^ 2 * A 1 1 ^ 2 := by rfl

/-- Definitional formula for the `u * v ^ 3` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_d (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).d =
      4 * F.a * A 0 0 * A 0 1 ^ 3 +
        F.b * A 0 1 ^ 2 * (A 0 1 * A 1 0 + 3 * A 0 0 * A 1 1) +
        2 * F.c * A 0 1 * A 1 1 * (A 0 1 * A 1 0 + A 0 0 * A 1 1) +
        F.d * A 1 1 ^ 2 * (3 * A 0 1 * A 1 0 + A 0 0 * A 1 1) +
        4 * F.e * A 1 0 * A 1 1 ^ 3 := by rfl

/-- Definitional formula for the `v ^ 4` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_e (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).e =
      F.a * A 0 1 ^ 4 + F.b * A 0 1 ^ 3 * A 1 1 + F.c * A 0 1 ^ 2 * A 1 1 ^ 2 +
        F.d * A 0 1 * A 1 1 ^ 3 + F.e * A 1 1 ^ 4 := by rfl

/-- Evaluating `F.actMatrix A` at `(u, v)` substitutes `A` into the variables `(u, v)`. -/
@[simp, grind =] theorem eval_actMatrix (F : BinaryQuarticForm R)
    (A : Matrix (Fin 2) (Fin 2) R) (u v : R) :
    (F.actMatrix A).eval u v = F.eval (A 0 0 * u + A 0 1 * v) (A 1 0 * u + A 1 1 * v) := by
  simp only [eval_def, actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d, actMatrix_e]
  ring

/-- Evaluating `F.actMatrix A` at the adjugate vector `(A 1 1 * u - A 0 1 * v, -A 1 0 * u +
A 0 0 * v)` yields `A.det ^ 4 * F.eval u v`. -/
theorem eval_actMatrix_adjugate (F : BinaryQuarticForm R)
    (A : Matrix (Fin 2) (Fin 2) R) (u v : R) :
    (F.actMatrix A).eval (A 1 1 * u - A 0 1 * v) (-A 1 0 * u + A 0 0 * v) =
      A.det ^ 4 * F.eval u v := by
  rw [eval_actMatrix]
  have h1 : A 0 0 * (A 1 1 * u - A 0 1 * v) + A 0 1 * (-A 1 0 * u + A 0 0 * v) = A.det * u := by
    rw [Matrix.det_fin_two]; ring
  have h2 : A 1 0 * (A 1 1 * u - A 0 1 * v) + A 1 1 * (-A 1 0 * u + A 0 0 * v) = A.det * v := by
    rw [Matrix.det_fin_two]; ring
  rw [h1, h2, eval_smul_args]

@[simp] theorem actMatrix_one (F : BinaryQuarticForm R) :
    F.actMatrix (1 : Matrix (Fin 2) (Fin 2) R) = F := by
  ext <;> simp

/-- `actMatrix` defines a right monoid action of `Matrix (Fin 2) (Fin 2) R`:
`(F.actMatrix A).actMatrix B = F.actMatrix (A * B)`. -/
theorem actMatrix_mul (F : BinaryQuarticForm R) (A B : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).actMatrix B = F.actMatrix (A * B) := by
  ext <;>
    simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d, actMatrix_e,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

@[simp] theorem actMatrix_zero_form (A : Matrix (Fin 2) (Fin 2) R) :
    (0 : BinaryQuarticForm R).actMatrix A = 0 := by
  ext <;> simp

@[simp] theorem actMatrix_neg_form (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (-F).actMatrix A = -(F.actMatrix A) := by
  ext <;> simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d, actMatrix_e,
    neg_a, neg_b, neg_c, neg_d, neg_e] <;> ring

@[simp] theorem actMatrix_add (F G : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F + G).actMatrix A = F.actMatrix A + G.actMatrix A := by
  ext <;> simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d, actMatrix_e,
    add_a, add_b, add_c, add_d, add_e] <;> ring

@[simp] theorem actMatrix_smul (r : R) (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (r • F).actMatrix A = r • F.actMatrix A := by
  ext <;> simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d, actMatrix_e,
    smul_a, smul_b, smul_c, smul_d, smul_e, smul_eq_mul] <;> ring

/-- Mapping coefficients commutes with the matrix substitution action. -/
theorem actMatrix_map (φ : R →+* S) (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).map φ = (F.map φ).actMatrix (A.map φ) := by
  ext <;> simp [map_ofNat]

/-- Weight-$4$ covariance of the classical invariant `invI` under $2 \times 2$ matrix
substitution. -/
theorem invI_actMatrix (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).invI = A.det ^ 4 * F.invI := by
  rw [invI_def, invI_def, Polynomial.quarticI_def, Polynomial.quarticI_def, Matrix.det_fin_two]
  simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d, actMatrix_e]
  ring

/-- Weight-$6$ covariance of the classical invariant `invJ` under $2 \times 2$ matrix
substitution. -/
theorem invJ_actMatrix (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).invJ = A.det ^ 6 * F.invJ := by
  rw [invJ_def, invJ_def, Polynomial.quarticJ_def, Polynomial.quarticJ_def, Matrix.det_fin_two]
  simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d, actMatrix_e]
  ring

private theorem disc_actMatrix_universal :
    let X : Fin 9 → MvPolynomial (Fin 9) ℤ := MvPolynomial.X
    let F : BinaryQuarticForm (MvPolynomial (Fin 9) ℤ) := ⟨X 0, X 1, X 2, X 3, X 4⟩
    let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 9) ℤ) :=
      Matrix.of ![![X 5, X 6], ![X 7, X 8]]
    (F.actMatrix A).disc = A.det ^ 12 * F.disc := by
  intro X F A
  have h27 : (27 : MvPolynomial (Fin 9) ℤ) * (F.actMatrix A).disc =
      27 * (A.det ^ 12 * F.disc) := by
    calc
      27 * (F.actMatrix A).disc
          = 4 * (F.actMatrix A).invI ^ 3 - (F.actMatrix A).invJ ^ 2 :=
            twenty_seven_mul_disc (F.actMatrix A)
      _ = 4 * (A.det ^ 4 * F.invI) ^ 3 - (A.det ^ 6 * F.invJ) ^ 2 := by
            rw [invI_actMatrix, invJ_actMatrix]
      _ = A.det ^ 12 * (4 * F.invI ^ 3 - F.invJ ^ 2) := by ring
      _ = A.det ^ 12 * (27 * F.disc) := by rw [twenty_seven_mul_disc]
      _ = 27 * (A.det ^ 12 * F.disc) := by ring
  have h27_ne : (27 : MvPolynomial (Fin 9) ℤ) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 9 → ℤ)) h
    simp only [map_ofNat] at h0
    norm_num at h0
  exact mul_left_cancel₀ h27_ne h27

/-- Weight-$12$ covariance of the quartic discriminant under arbitrary $2 \times 2$ matrix
substitution over any commutative ring `R`. -/
theorem disc_actMatrix (F : BinaryQuarticForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).disc = A.det ^ 12 * F.disc := by
  let vals : Fin 9 → R := ![F.a, F.b, F.c, F.d, F.e, A 0 0, A 0 1, A 1 0, A 1 1]
  let φ : MvPolynomial (Fin 9) ℤ →+* R := (MvPolynomial.aeval vals).toRingHom
  let Fu : BinaryQuarticForm (MvPolynomial (Fin 9) ℤ) :=
    ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩
  let Au : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 9) ℤ) :=
    Matrix.of ![![MvPolynomial.X 5, MvPolynomial.X 6], ![MvPolynomial.X 7, MvPolynomial.X 8]]
  have hFu : Fu.map φ = F := by
    ext <;> simp [Fu, φ, vals]
  have hAu : Au.map φ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Au, φ, vals]
  have hdet : φ Au.det = A.det := by
    rw [← hAu, RingHom.map_det φ Au, RingHom.mapMatrix_apply]
  have h := congrArg φ disc_actMatrix_universal
  change φ (Fu.actMatrix Au).disc = φ (Au.det ^ 12 * Fu.disc) at h
  rw [← disc_map, actMatrix_map, hFu, hAu, map_mul, map_pow, hdet, ← disc_map, hFu] at h
  exact h

/-- For `A : GL (Fin 2) ℤ`, substituting `A` preserves the discriminant of an integral binary
quartic form. -/
theorem disc_actMatrix_gl (A : GL (Fin 2) ℤ) (F : BinaryQuarticForm ℤ) :
    (F.actMatrix A.1).disc = F.disc := by
  rw [disc_actMatrix]
  have hdet : A.1.det ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det A) with h | h
    · have h1 : A.1.det = 1 := congrArg Units.val h
      rw [h1]; norm_num
    · have h1 : A.1.det = -1 := congrArg Units.val h
      rw [h1]; norm_num
  have h12 : A.1.det ^ 12 = 1 := by
    calc A.1.det ^ 12 = (A.1.det ^ 2) ^ 6 := by ring
      _ = 1 := by rw [hdet, one_pow]
  rw [h12, one_mul]

end MatrixAction

/-! ### `GL (Fin 2) ℤ`-equivalence and concrete witnesses -/

section GL2ZEquiv

/-- Two integral binary quartic forms `F, G : BinaryQuarticForm ℤ` are `GL (Fin 2) ℤ`-equivalent
(up to sign) if `G = ε • F.actMatrix A.1` for some `A : GL (Fin 2) ℤ` and `ε ∈ {-1, 1}`. -/
def IsGL2ZEquiv (F G : BinaryQuarticForm ℤ) : Prop :=
  ∃ (A : GL (Fin 2) ℤ) (ε : ℤ), ε ^ 2 = 1 ∧ G = ε • F.actMatrix A.1

/-- Definitional characterization of `BinaryQuarticForm.IsGL2ZEquiv`. -/
theorem isGL2ZEquiv_def (F G : BinaryQuarticForm ℤ) :
    IsGL2ZEquiv F G ↔ ∃ (A : GL (Fin 2) ℤ) (ε : ℤ), ε ^ 2 = 1 ∧ G = ε • F.actMatrix A.1 := by
  exact Iff.rfl

/-- `IsGL2ZEquiv` is reflexive. -/
@[refl] theorem IsGL2ZEquiv.refl (F : BinaryQuarticForm ℤ) : IsGL2ZEquiv F F :=
  ⟨1, 1, by norm_num, by simp⟩

/-- `IsGL2ZEquiv` is symmetric. -/
@[symm] theorem IsGL2ZEquiv.symm {F G : BinaryQuarticForm ℤ} (h : IsGL2ZEquiv F G) :
    IsGL2ZEquiv G F := by
  obtain ⟨A, ε, hε, rfl⟩ := h
  refine ⟨A⁻¹, ε, hε, ?_⟩
  have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) * (A⁻¹ : GL (Fin 2) ℤ).1 = 1 := by
    have hmul := congrArg Units.val (mul_inv_cancel A)
    simpa only [Units.val_mul, Units.val_one] using hmul
  rw [actMatrix_smul, actMatrix_mul, hA, actMatrix_one, smul_smul,
    ← pow_two, hε, one_smul]

/-- `IsGL2ZEquiv` is transitive. -/
@[trans] theorem IsGL2ZEquiv.trans {F G H : BinaryQuarticForm ℤ}
    (hFG : IsGL2ZEquiv F G) (hGH : IsGL2ZEquiv G H) : IsGL2ZEquiv F H := by
  obtain ⟨A, ε₁, hε₁, rfl⟩ := hFG
  obtain ⟨B, ε₂, hε₂, rfl⟩ := hGH
  refine ⟨A * B, ε₂ * ε₁, by rw [mul_pow, hε₂, hε₁, one_mul], ?_⟩
  rw [actMatrix_smul, actMatrix_mul, smul_smul, Units.val_mul]

/-- `GL (Fin 2) ℤ`-equivalent integral binary quartic forms have the same discriminant. -/
theorem IsGL2ZEquiv.disc_eq {F G : BinaryQuarticForm ℤ} (h : IsGL2ZEquiv F G) :
    G.disc = F.disc := by
  obtain ⟨A, ε, hε, rfl⟩ := h
  rw [disc_smul, disc_actMatrix_gl]
  have h6 : ε ^ 6 = 1 := by calc ε ^ 6 = (ε ^ 2) ^ 3 := by ring
    _ = 1 := by rw [hε, one_pow]
  rw [h6, one_mul]

/-! ### Concrete `[Nontrivial]` witnesses -/

/-- Witness of an integral binary quartic form with positive discriminant:
$F(u, v) = u^4 + v^4$ has $\Delta(F) = 256 > 0$. -/
theorem disc_mk_one_zero_zero_zero_one :
    (⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ).disc = 256 := by
  rw [disc_def, Polynomial.quarticDisc_def]; norm_num

/-- Non-vacuity witness: there exists an integral binary quartic form of strictly positive
discriminant. -/
theorem exists_disc_pos : ∃ F : BinaryQuarticForm ℤ, 0 < F.disc :=
  ⟨⟨1, 0, 0, 0, 1⟩, by rw [disc_mk_one_zero_zero_zero_one]; norm_num⟩

/-- Witness of an integral binary quartic form with negative discriminant:
$F(u, v) = u^4 - v^4$ has $\Delta(F) = -256 < 0$. -/
theorem disc_mk_one_zero_zero_zero_neg_one :
    (⟨1, 0, 0, 0, -1⟩ : BinaryQuarticForm ℤ).disc = -256 := by
  rw [disc_def, Polynomial.quarticDisc_def]; norm_num

/-- Non-vacuity witness: there exists an integral binary quartic form of strictly negative
discriminant. -/
theorem exists_disc_neg : ∃ F : BinaryQuarticForm ℤ, F.disc < 0 :=
  ⟨⟨1, 0, 0, 0, -1⟩, by rw [disc_mk_one_zero_zero_zero_neg_one]; norm_num⟩

/-- Non-vacuity witness: there exist distinct integral binary quartic forms that are
`GL (Fin 2) ℤ`-equivalent (namely $u^4 + v^4$ and $-u^4 - v^4$). -/
theorem exists_isGL2ZEquiv : ∃ F G : BinaryQuarticForm ℤ, F ≠ G ∧ IsGL2ZEquiv F G := by
  refine ⟨⟨1, 0, 0, 0, 1⟩, ⟨-1, 0, 0, 0, -1⟩, ?_, 1, -1, by norm_num, ?_⟩
  · intro h; have ha := congrArg BinaryQuarticForm.a h; norm_num at ha
  · ext <;> simp

/-- Non-tautology witness: $u^4 + v^4$ (discriminant $256$) and $u^4 - v^4$ (discriminant $-256$)
are not `GL (Fin 2) ℤ`-equivalent. -/
theorem not_isGL2ZEquiv_mk_one_zero_zero_zero_one_neg :
    ¬ IsGL2ZEquiv (⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ) ⟨1, 0, 0, 0, -1⟩ := by
  intro h; have hd := h.disc_eq
  rw [disc_mk_one_zero_zero_zero_one, disc_mk_one_zero_zero_zero_neg_one] at hd; norm_num at hd

/-- Non-tautology witness: there exist integral binary quartic forms that are not
`GL (Fin 2) ℤ`-equivalent. -/
theorem exists_not_isGL2ZEquiv : ∃ F G : BinaryQuarticForm ℤ, ¬ IsGL2ZEquiv F G :=
  ⟨⟨1, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, -1⟩, not_isGL2ZEquiv_mk_one_zero_zero_zero_one_neg⟩

end GL2ZEquiv

end BinaryQuarticForm

end PaperLib
