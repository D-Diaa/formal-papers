module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Binary Cubic Forms, Discriminants, and Matrix Actions

This module defines binary cubic forms $F(u, v) = a u^3 + b u^2 v + c u v^2 + d v^3$ over a ring
or commutative ring as `PaperLib.BinaryCubicForm R`, bridges them to univariate cubic polynomials
(`Cubic.toPoly`) and homogeneous degree-$3$ bivariate polynomials (`MvPolynomial (Fin 2) R`),
develops their classical five-term discriminant `disc` (including the root-factorization formula and
comparison with `Cubic.discr` and `Polynomial.discr`), and establishes weight-$6$ covariance under
the right substitution action of $2 \times 2$ matrices and `GL (Fin 2) ℤ`-equivalence.

## Main definitions

- `PaperLib.BinaryCubicForm`: binary cubic forms $(a, b, c, d)$ over `R`.
- `PaperLib.BinaryCubicForm.equivProd`, `PaperLib.BinaryCubicForm.addEquivProd`,
  `PaperLib.BinaryCubicForm.map`: coefficient equivalences to `R × R × R × R` and
  ring-homomorphism base change.
- `PaperLib.BinaryCubicForm.eval`, `PaperLib.BinaryCubicForm.toPoly`,
  `PaperLib.BinaryCubicForm.toHomogeneousPoly`: bivariate evaluation, univariate
  dehomogenization, and homogeneous degree-$3$ bivariate polynomial representation.
- `PaperLib.BinaryCubicForm.disc`, `PaperLib.BinaryCubicForm.ofLinearFactors`: classical
  five-term discriminant and cubic form constructed from three linear factors.
- `PaperLib.BinaryCubicForm.actMatrix`, `PaperLib.BinaryCubicForm.IsGL2ZEquiv`: right
  substitution action of $2 \times 2$ matrices and `GL (Fin 2) ℤ`-equivalence up to sign.

## Main results

- `PaperLib.BinaryCubicForm.eval_toPoly`,
  `PaperLib.BinaryCubicForm.isHomogeneous_toHomogeneousPoly`,
  `PaperLib.BinaryCubicForm.eval_toHomogeneousPoly`: agreement of bivariate evaluation with the
  dehomogenized univariate and homogeneous bivariate polynomials.
- `PaperLib.BinaryCubicForm.disc_eq_cubic_discr`,
  `PaperLib.BinaryCubicForm.disc_eq_toPoly_discr`: comparison with `Cubic.discr` and
  `Polynomial.discr`.
- `PaperLib.BinaryCubicForm.eval_ofLinearFactors`,
  `PaperLib.BinaryCubicForm.disc_of_linearFactors`,
  `PaperLib.BinaryCubicForm.disc_of_monic_linearFactors`: root-factorization formulas for the
  cubic discriminant.
- `PaperLib.BinaryCubicForm.eval_actMatrix`,
  `PaperLib.BinaryCubicForm.eval_actMatrix_adjugate`, `PaperLib.BinaryCubicForm.actMatrix_one`,
  `PaperLib.BinaryCubicForm.actMatrix_mul`: right monoid action laws and adjugate evaluation
  identity.
- `PaperLib.BinaryCubicForm.disc_actMatrix`, `PaperLib.BinaryCubicForm.disc_actMatrix_gl`,
  `PaperLib.BinaryCubicForm.IsGL2ZEquiv.refl`, `PaperLib.BinaryCubicForm.IsGL2ZEquiv.symm`,
  `PaperLib.BinaryCubicForm.IsGL2ZEquiv.trans`, `PaperLib.BinaryCubicForm.IsGL2ZEquiv.disc_eq`:
  weight-$6$ discriminant covariance under $2 \times 2$ matrices and invariance under
  `GL (Fin 2) ℤ`-equivalence.

## References

- H. Davenport (1951), *On the Class-Number of Binary Cubic Forms (II)*, Journal of the London
  Mathematical Society (doi:10.1112/jlms/s1-26.3.192).
- T. Shintani (1972), *On Dirichlet series whose coefficients are class numbers of integral binary
  cubic forms*, Journal of the Mathematical Society of Japan (doi:10.2969/jmsj/02410132).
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

/-- A binary cubic form $F(u, v) = a u^3 + b u^2 v + c u v^2 + d v^3$ over `R`, recorded by its
four coefficients `(a, b, c, d)`. -/
@[ext]
structure BinaryCubicForm (R : Type*) where
  /-- The coefficient of $u^3$. -/
  a : R
  /-- The coefficient of $u^2 v$. -/
  b : R
  /-- The coefficient of $u v^2$. -/
  c : R
  /-- The coefficient of $v^3$. -/
  d : R
  deriving DecidableEq

namespace BinaryCubicForm

/-! ### Coefficient equivalence and algebraic instances -/

/-- The equivalence identifying a binary cubic form with its $4$-tuple of coefficients
`(a, b, c, d)`. -/
@[expose, simps]
def equivProd {R : Type*} : BinaryCubicForm R ≃ R × R × R × R where
  toFun F := (F.a, F.b, F.c, F.d)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- The zero binary cubic form has all four coefficients equal to zero. -/
instance instZero {R : Type*} [Zero R] : Zero (BinaryCubicForm R) where
  zero := ⟨0, 0, 0, 0⟩

/-- Coefficientwise addition of binary cubic forms. -/
instance instAdd {R : Type*} [Add R] : Add (BinaryCubicForm R) where
  add F G := ⟨F.a + G.a, F.b + G.b, F.c + G.c, F.d + G.d⟩

/-- Coefficientwise negation of binary cubic forms. -/
instance instNeg {R : Type*} [Neg R] : Neg (BinaryCubicForm R) where
  neg F := ⟨-F.a, -F.b, -F.c, -F.d⟩

/-- Coefficientwise subtraction of binary cubic forms. -/
instance instSub {R : Type*} [Sub R] : Sub (BinaryCubicForm R) where
  sub F G := ⟨F.a - G.a, F.b - G.b, F.c - G.c, F.d - G.d⟩

/-- Coefficientwise scalar multiplication on binary cubic forms. -/
instance instSMul {S R : Type*} [SMul S R] : SMul S (BinaryCubicForm R) where
  smul s F := ⟨s • F.a, s • F.b, s • F.c, s • F.d⟩

/-- Binary cubic forms over an additive commutative monoid form an additive commutative monoid. -/
instance instAddCommMonoid {R : Type*} [AddCommMonoid R] :
    AddCommMonoid (BinaryCubicForm R) :=
  Function.Injective.addCommMonoid equivProd equivProd.injective rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Binary cubic forms over an additive commutative group form an additive commutative group. -/
instance instAddCommGroup {R : Type*} [AddCommGroup R] :
    AddCommGroup (BinaryCubicForm R) :=
  Function.Injective.addCommGroup equivProd equivProd.injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The additive coefficient equivalence transporting the `S`-module structure to
`BinaryCubicForm R`. -/
@[expose, simps!]
def addEquivProd {R : Type*} [AddCommMonoid R] :
    BinaryCubicForm R ≃+ R × R × R × R :=
  { equivProd with map_add' := fun _ _ ↦ rfl }

/-- An `S`-module structure on `R` induces a coefficientwise `S`-module structure on
`BinaryCubicForm R`. -/
instance instModule {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (BinaryCubicForm R) :=
  Function.Injective.module S (addEquivProd (R := R)).toAddMonoidHom
    equivProd.injective (fun _ _ ↦ rfl)

section CoeffOps

@[simp, grind =] theorem zero_a {R : Type*} [Zero R] : (0 : BinaryCubicForm R).a = 0 := rfl

@[simp, grind =] theorem zero_b {R : Type*} [Zero R] : (0 : BinaryCubicForm R).b = 0 := rfl

@[simp, grind =] theorem zero_c {R : Type*} [Zero R] : (0 : BinaryCubicForm R).c = 0 := rfl

@[simp, grind =] theorem zero_d {R : Type*} [Zero R] : (0 : BinaryCubicForm R).d = 0 := rfl

section Add

variable {R : Type*} [Add R]

@[simp, grind =] theorem add_a (F G : BinaryCubicForm R) : (F + G).a = F.a + G.a := rfl

@[simp, grind =] theorem add_b (F G : BinaryCubicForm R) : (F + G).b = F.b + G.b := rfl

@[simp, grind =] theorem add_c (F G : BinaryCubicForm R) : (F + G).c = F.c + G.c := rfl

@[simp, grind =] theorem add_d (F G : BinaryCubicForm R) : (F + G).d = F.d + G.d := rfl

end Add

section Neg

variable {R : Type*} [Neg R]

@[simp, grind =] theorem neg_a (F : BinaryCubicForm R) : (-F).a = -F.a := rfl

@[simp, grind =] theorem neg_b (F : BinaryCubicForm R) : (-F).b = -F.b := rfl

@[simp, grind =] theorem neg_c (F : BinaryCubicForm R) : (-F).c = -F.c := rfl

@[simp, grind =] theorem neg_d (F : BinaryCubicForm R) : (-F).d = -F.d := rfl

end Neg

section Sub

variable {R : Type*} [Sub R]

@[simp, grind =] theorem sub_a (F G : BinaryCubicForm R) : (F - G).a = F.a - G.a := rfl

@[simp, grind =] theorem sub_b (F G : BinaryCubicForm R) : (F - G).b = F.b - G.b := rfl

@[simp, grind =] theorem sub_c (F G : BinaryCubicForm R) : (F - G).c = F.c - G.c := rfl

@[simp, grind =] theorem sub_d (F G : BinaryCubicForm R) : (F - G).d = F.d - G.d := rfl

end Sub

section SMul

variable {S R : Type*} [SMul S R]

@[simp, grind =] theorem smul_a (s : S) (F : BinaryCubicForm R) : (s • F).a = s • F.a := rfl

@[simp, grind =] theorem smul_b (s : S) (F : BinaryCubicForm R) : (s • F).b = s • F.b := rfl

@[simp, grind =] theorem smul_c (s : S) (F : BinaryCubicForm R) : (s • F).c = s • F.c := rfl

@[simp, grind =] theorem smul_d (s : S) (F : BinaryCubicForm R) : (s • F).d = s • F.d := rfl

end SMul

end CoeffOps

section Map

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- Push forward the coefficients of a binary cubic form along a ring homomorphism
`φ : R →+* S`. -/
def map (φ : R →+* S) (F : BinaryCubicForm R) : BinaryCubicForm S :=
  ⟨φ F.a, φ F.b, φ F.c, φ F.d⟩

/-- Definitional formula for `BinaryCubicForm.map`. -/
theorem map_def (φ : R →+* S) (F : BinaryCubicForm R) :
    F.map φ = ⟨φ F.a, φ F.b, φ F.c, φ F.d⟩ := by rfl

@[simp, grind =] theorem map_a (φ : R →+* S) (F : BinaryCubicForm R) :
    (F.map φ).a = φ F.a := by rfl

@[simp, grind =] theorem map_b (φ : R →+* S) (F : BinaryCubicForm R) :
    (F.map φ).b = φ F.b := by rfl

@[simp, grind =] theorem map_c (φ : R →+* S) (F : BinaryCubicForm R) :
    (F.map φ).c = φ F.c := by rfl

@[simp, grind =] theorem map_d (φ : R →+* S) (F : BinaryCubicForm R) :
    (F.map φ).d = φ F.d := by rfl

@[simp] theorem map_id (F : BinaryCubicForm R) : F.map (RingHom.id R) = F := by rfl

@[simp] theorem map_map (φ : R →+* S) (ψ : S →+* T) (F : BinaryCubicForm R) :
    (F.map φ).map ψ = F.map (ψ.comp φ) := by rfl

@[simp] theorem map_zero (φ : R →+* S) : (0 : BinaryCubicForm R).map φ = 0 := by
  ext <;> simp

@[simp] theorem map_add (φ : R →+* S) (F G : BinaryCubicForm R) :
    (F + G).map φ = F.map φ + G.map φ := by
  ext <;> simp

@[simp] theorem map_smul (φ : R →+* S) (r : R) (F : BinaryCubicForm R) :
    (r • F).map φ = φ r • F.map φ := by
  ext <;> simp

end Map

/-! ### Evaluation, univariate polynomial, and homogeneous polynomial -/

section EvalSemiring

variable {R : Type*} [Semiring R]

/-- Evaluate the binary cubic form `F = ⟨a, b, c, d⟩` at `(u, v)`, yielding
$a u^3 + b u^2 v + c u v^2 + d v^3$. -/
def eval (F : BinaryCubicForm R) (u v : R) : R :=
  F.a * u ^ 3 + F.b * u ^ 2 * v + F.c * u * v ^ 2 + F.d * v ^ 3

/-- Definitional formula for `BinaryCubicForm.eval`. -/
theorem eval_def (F : BinaryCubicForm R) (u v : R) :
    F.eval u v = F.a * u ^ 3 + F.b * u ^ 2 * v + F.c * u * v ^ 2 + F.d * v ^ 3 := by rfl

@[simp, grind =] theorem eval_mk (a b c d u v : R) :
    (⟨a, b, c, d⟩ : BinaryCubicForm R).eval u v =
      a * u ^ 3 + b * u ^ 2 * v + c * u * v ^ 2 + d * v ^ 3 := by rfl

@[simp, grind =] theorem eval_zero_right (F : BinaryCubicForm R) (u : R) :
    F.eval u 0 = F.a * u ^ 3 := by simp [eval_def]

/-- Evaluating a binary cubic form at `(1, 0)` extracts its leading coefficient `a`. -/
@[grind =] theorem eval_one_zero (F : BinaryCubicForm R) : F.eval 1 0 = F.a := by
  simp [eval_def]

@[simp, grind =] theorem eval_zero_one (F : BinaryCubicForm R) : F.eval 0 1 = F.d := by
  simp [eval_def]

@[simp, grind =] theorem eval_zero_form (u v : R) : (0 : BinaryCubicForm R).eval u v = 0 := by
  simp [eval_def]

@[simp, grind =] theorem eval_add (F G : BinaryCubicForm R) (u v : R) :
    (F + G).eval u v = F.eval u v + G.eval u v := by
  simp only [eval_def, add_a, add_b, add_c, add_d, add_mul]; abel

@[simp, grind =] theorem eval_smul_form (r : R) (F : BinaryCubicForm R) (u v : R) :
    (r • F).eval u v = r * F.eval u v := by
  simp only [eval_def, smul_a, smul_b, smul_c, smul_d, smul_eq_mul, mul_add, mul_assoc]

@[simp] theorem eval_map {S : Type*} [Semiring S] (φ : R →+* S) (F : BinaryCubicForm R)
    (u v : R) : (F.map φ).eval (φ u) (φ v) = φ (F.eval u v) := by simp [eval_def]

/-- The dehomogenized univariate polynomial $F(X, 1) = a X^3 + b X^2 + c X + d \in R[X]$, bridged
to `Cubic.toPoly`. -/
noncomputable def toPoly (F : BinaryCubicForm R) : R[X] :=
  Cubic.toPoly ⟨F.a, F.b, F.c, F.d⟩

/-- Definitional formula for `BinaryCubicForm.toPoly`. -/
theorem toPoly_def (F : BinaryCubicForm R) :
    F.toPoly = Cubic.toPoly ⟨F.a, F.b, F.c, F.d⟩ := by rfl

@[simp, grind =] theorem coeff_toPoly_three (F : BinaryCubicForm R) : F.toPoly.coeff 3 = F.a :=
  Cubic.coeff_eq_a

@[simp, grind =] theorem coeff_toPoly_two (F : BinaryCubicForm R) : F.toPoly.coeff 2 = F.b :=
  Cubic.coeff_eq_b

@[simp, grind =] theorem coeff_toPoly_one (F : BinaryCubicForm R) : F.toPoly.coeff 1 = F.c :=
  Cubic.coeff_eq_c

@[simp, grind =] theorem coeff_toPoly_zero (F : BinaryCubicForm R) : F.toPoly.coeff 0 = F.d :=
  Cubic.coeff_eq_d

/-- All coefficients of `F.toPoly` in degrees strictly greater than $3$ vanish. -/
theorem coeff_toPoly_of_gt {n : ℕ} (hn : 3 < n) (F : BinaryCubicForm R) :
    F.toPoly.coeff n = 0 :=
  Cubic.coeff_eq_zero hn

/-- The natural degree of `F.toPoly` is at most $3$. -/
theorem natDegree_toPoly_le (F : BinaryCubicForm R) : F.toPoly.natDegree ≤ 3 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_toPoly_of_gt hn F

/-- When `F.a ≠ 0`, `F.toPoly` has natural degree $3$. -/
theorem natDegree_toPoly_of_a_ne_zero {F : BinaryCubicForm R} (ha : F.a ≠ 0) :
    F.toPoly.natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero ha

/-- When `F.a = 1`, the dehomogenized polynomial `F.toPoly` is monic. -/
theorem monic_toPoly_of_a_eq_one {F : BinaryCubicForm R} (ha : F.a = 1) : F.toPoly.Monic :=
  Cubic.monic_of_a_eq_one ha

/-- Over any semiring $R$, a binary cubic form `F` with `F.a ≠ 0` has monic dehomogenized
polynomial `F.toPoly` if and only if `F.a = 1`. -/
theorem monic_toPoly_iff {F : BinaryCubicForm R} (ha : F.a ≠ 0) :
    F.toPoly.Monic ↔ F.a = 1 := by
  refine ⟨fun h ↦ ?_, monic_toPoly_of_a_eq_one⟩
  have hlead : F.toPoly.leadingCoeff = 1 := h
  rw [toPoly_def, Cubic.leadingCoeff_of_a_ne_zero ha] at hlead
  exact hlead

end EvalSemiring

section EvalRing

variable {R : Type*} [Ring R]

@[simp, grind =] theorem eval_neg_form (F : BinaryCubicForm R) (u v : R) :
    (-F).eval u v = -F.eval u v := by
  simp only [eval_def, neg_a, neg_b, neg_c, neg_d, neg_mul]; abel

end EvalRing

section EvalCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Degree-$3$ homogeneity of `BinaryCubicForm.eval` in `(u, v)`. -/
theorem eval_smul_args (F : BinaryCubicForm R) (t u v : R) :
    F.eval (t * u) (t * v) = t ^ 3 * F.eval u v := by
  simp only [eval_def]
  ring

/-- Evaluating `F.toPoly` at `u` agrees with `F.eval u 1`. -/
@[simp, grind =] theorem eval_toPoly (F : BinaryCubicForm R) (u : R) :
    F.toPoly.eval u = F.eval u 1 := by
  rw [toPoly_def, Cubic.toPoly, eval_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]

/-- The homogeneous degree-$3$ bivariate polynomial
$a X_0^3 + b X_0^2 X_1 + c X_0 X_1^2 + d X_1^3 \in R[X_0, X_1]$ associated to `F`. -/
noncomputable def toHomogeneousPoly (F : BinaryCubicForm R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.C F.a * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C F.b * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.C F.c * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C F.d * MvPolynomial.X 1 ^ 3

/-- Definitional formula for `BinaryCubicForm.toHomogeneousPoly`. -/
theorem toHomogeneousPoly_def (F : BinaryCubicForm R) :
    F.toHomogeneousPoly =
      MvPolynomial.C F.a * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C F.b * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C F.c * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C F.d * MvPolynomial.X 1 ^ 3 := by rfl

/-- The bivariate polynomial `F.toHomogeneousPoly` is homogeneous of degree $3$. -/
theorem isHomogeneous_toHomogeneousPoly (F : BinaryCubicForm R) :
    F.toHomogeneousPoly.IsHomogeneous 3 := by
  rw [toHomogeneousPoly_def]
  have hX0 : MvPolynomial.IsHomogeneous (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) 1 :=
    MvPolynomial.isHomogeneous_X R 0
  have hX1 : MvPolynomial.IsHomogeneous (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) 1 :=
    MvPolynomial.isHomogeneous_X R 1
  have h0 : (MvPolynomial.C F.a * MvPolynomial.X (0 : Fin 2) ^ 3).IsHomogeneous 3 := by
    simpa using (hX0.pow 3).C_mul F.a
  have h1 :
      (MvPolynomial.C F.b * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1).IsHomogeneous 3 := by
    simpa using ((hX0.pow 2).C_mul F.b).mul hX1
  have h2 :
      (MvPolynomial.C F.c * MvPolynomial.X (0 : Fin 2) *
        MvPolynomial.X 1 ^ 2).IsHomogeneous 3 := by
    simpa using (hX0.C_mul F.c).mul (hX1.pow 2)
  have h3 : (MvPolynomial.C F.d * MvPolynomial.X (1 : Fin 2) ^ 3).IsHomogeneous 3 := by
    simpa using (hX1.pow 3).C_mul F.d
  exact ((h0.add h1).add h2).add h3

/-- Evaluating `F.toHomogeneousPoly` at `![u, v]` recovers `F.eval u v`. -/
@[simp, grind =] theorem eval_toHomogeneousPoly (F : BinaryCubicForm R) (u v : R) :
    MvPolynomial.eval ![u, v] F.toHomogeneousPoly = F.eval u v := by
  rw [toHomogeneousPoly_def, eval_def]
  simp [MvPolynomial.eval_C, MvPolynomial.eval_X]

end EvalCommSemiring

section EvalCommRing

variable {R : Type*} [CommRing R]

@[simp] theorem eval_neg (F : BinaryCubicForm R) (u v : R) :
    F.eval (-u) (-v) = -F.eval u v := by
  simp only [eval_def]
  ring

end EvalCommRing

/-! ### Classical discriminant and root factorization -/

section DiscriminantRing

variable {R : Type*} [Ring R]

/-- The classical homogeneous degree-$4$, weight-$6$ discriminant
$\Delta(F) = b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d$ of a binary cubic form. -/
def disc (F : BinaryCubicForm R) : R :=
  F.b ^ 2 * F.c ^ 2 - 4 * F.a * F.c ^ 3 - 4 * F.b ^ 3 * F.d -
    27 * F.a ^ 2 * F.d ^ 2 + 18 * F.a * F.b * F.c * F.d

/-- Definitional formula for `BinaryCubicForm.disc`. -/
theorem disc_def (F : BinaryCubicForm R) :
    F.disc =
      F.b ^ 2 * F.c ^ 2 - 4 * F.a * F.c ^ 3 - 4 * F.b ^ 3 * F.d -
        27 * F.a ^ 2 * F.d ^ 2 + 18 * F.a * F.b * F.c * F.d := by rfl

/-- The binary cubic discriminant agrees definitionally with Mathlib's `Cubic.discr`. -/
theorem disc_eq_cubic_discr (F : BinaryCubicForm R) :
    F.disc = Cubic.discr ⟨F.a, F.b, F.c, F.d⟩ := by rfl

end DiscriminantRing

section DiscriminantCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

@[simp] theorem disc_neg (F : BinaryCubicForm R) : (-F).disc = F.disc := by
  simp only [disc_def, neg_a, neg_b, neg_c, neg_d]
  ring

/-- Scaling a binary cubic form by `t` scales `disc` by `t ^ 4`. -/
theorem disc_smul (t : R) (F : BinaryCubicForm R) : (t • F).disc = t ^ 4 * F.disc := by
  simp only [disc_def, smul_a, smul_b, smul_c, smul_d, smul_eq_mul]
  ring

@[simp] theorem disc_map (φ : R →+* S) (F : BinaryCubicForm R) : (F.map φ).disc = φ F.disc := by
  simp [disc_def, map_ofNat]

/-- For a binary cubic form with nonzero leading coefficient (`F.a ≠ 0`), `F.disc` equals
Mathlib's resultant discriminant `F.toPoly.discr`. -/
theorem disc_eq_toPoly_discr {F : BinaryCubicForm R} (ha : F.a ≠ 0) :
    F.disc = F.toPoly.discr := by
  rw [disc_eq_cubic_discr, toPoly_def, Cubic.toPoly_discr ha]

/-- The binary cubic form $\prod_{i=1}^3 (\alpha_i u - \beta_i v)$ built from three linear factors
over `R`. -/
def ofLinearFactors (α₁ β₁ α₂ β₂ α₃ β₃ : R) : BinaryCubicForm R where
  a := α₁ * α₂ * α₃
  b := -(α₁ * α₂ * β₃ + α₁ * β₂ * α₃ + β₁ * α₂ * α₃)
  c := α₁ * β₂ * β₃ + β₁ * α₂ * β₃ + β₁ * β₂ * α₃
  d := -(β₁ * β₂ * β₃)

/-- Definitional formula for `BinaryCubicForm.ofLinearFactors`. -/
theorem ofLinearFactors_def (α₁ β₁ α₂ β₂ α₃ β₃ : R) :
    ofLinearFactors α₁ β₁ α₂ β₂ α₃ β₃ =
      ⟨α₁ * α₂ * α₃,
       -(α₁ * α₂ * β₃ + α₁ * β₂ * α₃ + β₁ * α₂ * α₃),
       α₁ * β₂ * β₃ + β₁ * α₂ * β₃ + β₁ * β₂ * α₃,
       -(β₁ * β₂ * β₃)⟩ := by rfl

/-- Evaluating `ofLinearFactors α₁ β₁ α₂ β₂ α₃ β₃` at `(u, v)` equals the product
$\prod_{i=1}^3 (\alpha_i u - \beta_i v)$. -/
@[simp, grind =] theorem eval_ofLinearFactors (α₁ β₁ α₂ β₂ α₃ β₃ u v : R) :
    (ofLinearFactors α₁ β₁ α₂ β₂ α₃ β₃).eval u v =
      (α₁ * u - β₁ * v) * (α₂ * u - β₂ * v) * (α₃ * u - β₃ * v) := by
  rw [ofLinearFactors_def, eval_mk]
  ring

/-- Projective root-factorization formula for the cubic discriminant: if
$F(u, v) = \prod_{i=1}^3 (\alpha_i u - \beta_i v)$, then
$\Delta(F) = \prod_{1 \le i < j \le 3} (\alpha_i \beta_j - \alpha_j \beta_i)^2$. -/
theorem disc_of_linearFactors (α₁ β₁ α₂ β₂ α₃ β₃ : R) :
    (ofLinearFactors α₁ β₁ α₂ β₂ α₃ β₃).disc =
      ((α₁ * β₂ - α₂ * β₁) * (α₁ * β₃ - α₃ * β₁) * (α₂ * β₃ - α₃ * β₂)) ^ 2 := by
  rw [disc_def, ofLinearFactors_def]
  ring

/-- Monic root-factorization specialization: for $F(u, v) = \prod_{i=1}^3 (u - r_i v)$,
$\Delta(F) = \prod_{1 \le i < j \le 3} (r_i - r_j)^2$. -/
theorem disc_of_monic_linearFactors (r₁ r₂ r₃ : R) :
    (ofLinearFactors 1 r₁ 1 r₂ 1 r₃).disc =
      ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  rw [disc_of_linearFactors]
  ring

end DiscriminantCommRing

/-! ### Matrix substitution action and `GL (Fin 2) ℤ`-equivalence -/

section MatrixAction

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Right substitution action of a $2 \times 2$ matrix $A$ on a binary cubic form `F`,
characterized by $(F \cdot A)(u, v) = F(A_{00} u + A_{01} v, A_{10} u + A_{11} v)$. -/
def actMatrix (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) : BinaryCubicForm R where
  a := F.a * A 0 0 ^ 3 + F.b * A 0 0 ^ 2 * A 1 0 + F.c * A 0 0 * A 1 0 ^ 2 + F.d * A 1 0 ^ 3
  b := 3 * F.a * A 0 0 ^ 2 * A 0 1 +
    F.b * (A 0 0 ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
    F.c * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * A 1 0 ^ 2) +
    3 * F.d * A 1 0 ^ 2 * A 1 1
  c := 3 * F.a * A 0 0 * A 0 1 ^ 2 +
    F.b * (A 0 1 ^ 2 * A 1 0 + 2 * A 0 0 * A 0 1 * A 1 1) +
    F.c * (2 * A 0 1 * A 1 0 * A 1 1 + A 0 0 * A 1 1 ^ 2) +
    3 * F.d * A 1 0 * A 1 1 ^ 2
  d := F.a * A 0 1 ^ 3 + F.b * A 0 1 ^ 2 * A 1 1 + F.c * A 0 1 * A 1 1 ^ 2 + F.d * A 1 1 ^ 3

/-- Definitional formula for the `u ^ 3` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_a (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).a =
      F.a * A 0 0 ^ 3 + F.b * A 0 0 ^ 2 * A 1 0 + F.c * A 0 0 * A 1 0 ^ 2 +
        F.d * A 1 0 ^ 3 := by rfl

/-- Definitional formula for the `u ^ 2 * v` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_b (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).b =
      3 * F.a * A 0 0 ^ 2 * A 0 1 +
        F.b * (A 0 0 ^ 2 * A 1 1 + 2 * A 0 0 * A 0 1 * A 1 0) +
        F.c * (2 * A 0 0 * A 1 0 * A 1 1 + A 0 1 * A 1 0 ^ 2) +
        3 * F.d * A 1 0 ^ 2 * A 1 1 := by rfl

/-- Definitional formula for the `u * v ^ 2` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_c (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).c =
      3 * F.a * A 0 0 * A 0 1 ^ 2 +
        F.b * (A 0 1 ^ 2 * A 1 0 + 2 * A 0 0 * A 0 1 * A 1 1) +
        F.c * (2 * A 0 1 * A 1 0 * A 1 1 + A 0 0 * A 1 1 ^ 2) +
        3 * F.d * A 1 0 * A 1 1 ^ 2 := by rfl

/-- Definitional formula for the `v ^ 3` coefficient of `F.actMatrix A`. -/
@[simp, grind =] theorem actMatrix_d (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).d =
      F.a * A 0 1 ^ 3 + F.b * A 0 1 ^ 2 * A 1 1 + F.c * A 0 1 * A 1 1 ^ 2 +
        F.d * A 1 1 ^ 3 := by rfl

/-- Evaluating `F.actMatrix A` at `(u, v)` substitutes `A` into the variables `(u, v)`. -/
@[simp, grind =] theorem eval_actMatrix (F : BinaryCubicForm R)
    (A : Matrix (Fin 2) (Fin 2) R) (u v : R) :
    (F.actMatrix A).eval u v = F.eval (A 0 0 * u + A 0 1 * v) (A 1 0 * u + A 1 1 * v) := by
  simp only [eval_def, actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d]
  ring

/-- Evaluating `F.actMatrix A` at the adjugate vector `(A 1 1 * u - A 0 1 * v, -A 1 0 * u +
A 0 0 * v)` yields `A.det ^ 3 * F.eval u v`. -/
theorem eval_actMatrix_adjugate (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) (u v : R) :
    (F.actMatrix A).eval (A 1 1 * u - A 0 1 * v) (-A 1 0 * u + A 0 0 * v) =
      A.det ^ 3 * F.eval u v := by
  rw [eval_actMatrix]
  have h1 : A 0 0 * (A 1 1 * u - A 0 1 * v) + A 0 1 * (-A 1 0 * u + A 0 0 * v) = A.det * u := by
    rw [Matrix.det_fin_two]; ring
  have h2 : A 1 0 * (A 1 1 * u - A 0 1 * v) + A 1 1 * (-A 1 0 * u + A 0 0 * v) = A.det * v := by
    rw [Matrix.det_fin_two]; ring
  rw [h1, h2, eval_smul_args]

@[simp] theorem actMatrix_one (F : BinaryCubicForm R) :
    F.actMatrix (1 : Matrix (Fin 2) (Fin 2) R) = F := by
  ext <;> simp

/-- `actMatrix` defines a right monoid action of `Matrix (Fin 2) (Fin 2) R`:
`(F.actMatrix A).actMatrix B = F.actMatrix (A * B)`. -/
theorem actMatrix_mul (F : BinaryCubicForm R) (A B : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).actMatrix B = F.actMatrix (A * B) := by
  ext <;>
    simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

@[simp] theorem actMatrix_zero_form (A : Matrix (Fin 2) (Fin 2) R) :
    (0 : BinaryCubicForm R).actMatrix A = 0 := by
  ext <;> simp

@[simp] theorem actMatrix_neg_form (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (-F).actMatrix A = -(F.actMatrix A) := by
  ext <;> simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d,
    neg_a, neg_b, neg_c, neg_d] <;> ring

@[simp] theorem actMatrix_add (F G : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F + G).actMatrix A = F.actMatrix A + G.actMatrix A := by
  ext <;> simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d,
    add_a, add_b, add_c, add_d] <;> ring

@[simp] theorem actMatrix_smul (r : R) (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (r • F).actMatrix A = r • F.actMatrix A := by
  ext <;> simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d,
    smul_a, smul_b, smul_c, smul_d, smul_eq_mul] <;> ring

/-- Mapping coefficients commutes with the matrix substitution action. -/
theorem actMatrix_map (φ : R →+* S) (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).map φ = (F.map φ).actMatrix (A.map φ) := by
  ext <;> simp [map_ofNat]

/-- Weight-$6$ covariance of the cubic discriminant under arbitrary $2 \times 2$ matrix
substitution over any commutative ring `R`. -/
theorem disc_actMatrix (F : BinaryCubicForm R) (A : Matrix (Fin 2) (Fin 2) R) :
    (F.actMatrix A).disc = A.det ^ 6 * F.disc := by
  rw [disc_def, disc_def, Matrix.det_fin_two]
  simp only [actMatrix_a, actMatrix_b, actMatrix_c, actMatrix_d]
  ring

/-- For `A : GL (Fin 2) ℤ`, substituting `A` preserves the discriminant of an integral binary
cubic form. -/
theorem disc_actMatrix_gl (A : GL (Fin 2) ℤ) (F : BinaryCubicForm ℤ) :
    (F.actMatrix A.1).disc = F.disc := by
  rw [disc_actMatrix]
  have hdet : A.1.det ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det A) with h | h
    · have h1 : A.1.det = 1 := congrArg Units.val h
      rw [h1]; norm_num
    · have h1 : A.1.det = -1 := congrArg Units.val h
      rw [h1]; norm_num
  have h6 : A.1.det ^ 6 = 1 := by
    calc A.1.det ^ 6 = (A.1.det ^ 2) ^ 3 := by ring
      _ = 1 := by rw [hdet, one_pow]
  rw [h6, one_mul]

end MatrixAction

/-! ### `GL (Fin 2) ℤ`-equivalence and concrete witnesses -/

section GL2ZEquiv

/-- Two integral binary cubic forms `F, G : BinaryCubicForm ℤ` are `GL (Fin 2) ℤ`-equivalent
(up to sign) if `G = ε • F.actMatrix A.1` for some `A : GL (Fin 2) ℤ` and `ε ∈ {-1, 1}`. -/
def IsGL2ZEquiv (F G : BinaryCubicForm ℤ) : Prop :=
  ∃ (A : GL (Fin 2) ℤ) (ε : ℤ), ε ^ 2 = 1 ∧ G = ε • F.actMatrix A.1

/-- Definitional characterization of `BinaryCubicForm.IsGL2ZEquiv`. -/
theorem isGL2ZEquiv_def (F G : BinaryCubicForm ℤ) :
    IsGL2ZEquiv F G ↔ ∃ (A : GL (Fin 2) ℤ) (ε : ℤ), ε ^ 2 = 1 ∧ G = ε • F.actMatrix A.1 := by
  rfl

/-- `IsGL2ZEquiv` is reflexive. -/
@[refl] theorem IsGL2ZEquiv.refl (F : BinaryCubicForm ℤ) : IsGL2ZEquiv F F := by
  exact ⟨1, 1, by norm_num, by simp⟩

/-- `IsGL2ZEquiv` is symmetric. -/
@[symm] theorem IsGL2ZEquiv.symm {F G : BinaryCubicForm ℤ} (h : IsGL2ZEquiv F G) :
    IsGL2ZEquiv G F := by
  obtain ⟨A, ε, hε, rfl⟩ := h
  refine ⟨A⁻¹, ε, hε, ?_⟩
  have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) * (A⁻¹ : GL (Fin 2) ℤ).1 = 1 := by
    have hmul := congrArg Units.val (mul_inv_cancel A)
    simpa only [Units.val_mul, Units.val_one] using hmul
  rw [actMatrix_smul, actMatrix_mul, hA, actMatrix_one, smul_smul,
    ← pow_two, hε, one_smul]

/-- `IsGL2ZEquiv` is transitive. -/
@[trans] theorem IsGL2ZEquiv.trans {F G H : BinaryCubicForm ℤ}
    (hFG : IsGL2ZEquiv F G) (hGH : IsGL2ZEquiv G H) : IsGL2ZEquiv F H := by
  obtain ⟨A, ε₁, hε₁, rfl⟩ := hFG
  obtain ⟨B, ε₂, hε₂, rfl⟩ := hGH
  refine ⟨A * B, ε₂ * ε₁, by rw [mul_pow, hε₂, hε₁, one_mul], ?_⟩
  rw [actMatrix_smul, actMatrix_mul, smul_smul, Units.val_mul]

/-- `GL (Fin 2) ℤ`-equivalent integral binary cubic forms have the same discriminant. -/
theorem IsGL2ZEquiv.disc_eq {F G : BinaryCubicForm ℤ} (h : IsGL2ZEquiv F G) :
    G.disc = F.disc := by
  obtain ⟨A, ε, hε, rfl⟩ := h
  rw [disc_smul, disc_actMatrix_gl]
  have h4 : ε ^ 4 = 1 := by
    calc ε ^ 4 = (ε ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hε, one_pow]
  rw [h4, one_mul]

/-! ### Concrete `[Nontrivial]` witnesses -/

/-- Witness of an integral binary cubic form with positive discriminant:
$F(u, v) = u^3 - u v^2$ has $\Delta(F) = 4 > 0$. -/
theorem disc_mk_one_zero_neg_one_zero :
    (⟨1, 0, -1, 0⟩ : BinaryCubicForm ℤ).disc = 4 := by
  rw [disc_def]; norm_num

/-- Non-vacuity witness: there exists an integral binary cubic form of strictly positive
discriminant. -/
theorem exists_disc_pos : ∃ F : BinaryCubicForm ℤ, 0 < F.disc :=
  ⟨⟨1, 0, -1, 0⟩, by rw [disc_mk_one_zero_neg_one_zero]; norm_num⟩

/-- Witness of an integral binary cubic form with negative discriminant:
$F(u, v) = u^3 + v^3$ has $\Delta(F) = -27 < 0$. -/
theorem disc_mk_one_zero_zero_one :
    (⟨1, 0, 0, 1⟩ : BinaryCubicForm ℤ).disc = -27 := by
  rw [disc_def]; norm_num

/-- Non-vacuity witness: there exists an integral binary cubic form of strictly negative
discriminant. -/
theorem exists_disc_neg : ∃ F : BinaryCubicForm ℤ, F.disc < 0 :=
  ⟨⟨1, 0, 0, 1⟩, by rw [disc_mk_one_zero_zero_one]; norm_num⟩

/-- Non-vacuity witness: there exist distinct integral binary cubic forms that are
`GL (Fin 2) ℤ`-equivalent, namely $u^3 + v^3$ and $u^3 + 3 u^2 v + 3 u v^2 + 2 v^3$ via the
unimodular shear $\begin{psmallmatrix} 1 & 1 \\ 0 & 1 \end{psmallmatrix}$. -/
theorem exists_isGL2ZEquiv : ∃ F G : BinaryCubicForm ℤ, F ≠ G ∧ IsGL2ZEquiv F G := by
  let T : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0
  let Tinv : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then -1 else 0
  have hTTinv : T * Tinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Tinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hTinvT : Tinv * T = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Tinv, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨1, 0, 0, 1⟩, ⟨1, 3, 3, 2⟩, ?_, ⟨T, Tinv, hTTinv, hTinvT⟩, 1, by norm_num, ?_⟩
  · intro h; have hb := congrArg BinaryCubicForm.b h; norm_num at hb
  · ext <;> simp [T]

/-- Non-tautology witness: $u^3 + v^3$ (discriminant $-27$) and $u^3 - u v^2$ (discriminant $4$)
are not `GL (Fin 2) ℤ`-equivalent. -/
theorem not_isGL2ZEquiv_mk_one_zero_zero_one_neg :
    ¬ IsGL2ZEquiv (⟨1, 0, 0, 1⟩ : BinaryCubicForm ℤ) ⟨1, 0, -1, 0⟩ := by
  intro h; have hd := h.disc_eq
  rw [disc_mk_one_zero_zero_one, disc_mk_one_zero_neg_one_zero] at hd; norm_num at hd

/-- Non-tautology witness: there exist integral binary cubic forms that are not
`GL (Fin 2) ℤ`-equivalent. -/
theorem exists_not_isGL2ZEquiv : ∃ F G : BinaryCubicForm ℤ, ¬ IsGL2ZEquiv F G :=
  ⟨⟨1, 0, 0, 1⟩, ⟨1, 0, -1, 0⟩, not_isGL2ZEquiv_mk_one_zero_zero_one_neg⟩

end GL2ZEquiv

end BinaryCubicForm

end PaperLib
