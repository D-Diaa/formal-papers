module

public import PaperLib.Algebra.Polynomial.Indecomposable
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.DicksonDescent
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.MonodromyHurwitz
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Bivariate Difference Quotients and the Fried--Turnwald Absolute Irreducibility Theorem

This module develops the algebraic calculus of bivariate difference quotients
$\phi_f(X_0, X_1) = (f(X_0) - f(X_1)) / (X_0 - X_1) \in R[X_0, X_1]$ for univariate polynomials
$f \in R[X]$, establishes unconditional (under standard Lean axioms) quadratic base cases and
hypothesis-sharpness
counterexamples, and proves the Fried--Turnwald absolute irreducibility theorem (Fried 1970;
Turnwald 1995) together with its prime-field, irreducibility, and scheme-theoretic variety
corollaries:

1. **Bivariate difference quotient API and algebraic calculus** (`Polynomial`):
   `bivariateDiffQuotient`, linearity and base-change functoriality, the factorization identity
   $(X_0 - X_1)\,\phi_f(X_0, X_1) = f(X_0) - f(X_1)$, uniqueness over integral domains, diagonal
   derivative evaluation $\phi_f(x, x) = f'(x)$, the exact total degree formula
   $\deg(\phi_f) = \deg(f) - 1$, the Leibniz product rule, and the composition chain rule.
2. **Unconditional base cases under standard Lean axioms and hypothesis-sharpness
   counterexamples**:
   geometric irreducibility of total-degree-$1$ polynomials, the quadratic base case
   ($\deg(f) = 2$) in both algebraic and scheme-theoretic variety forms (with the explicit witness
   $X^2 + X$), geometric reducibility of bivariate homogeneous forms of degree $d \ge 2$, and three
   sharpness counterexamples demonstrating the necessity of each Fried--Turnwald hypothesis:
   decomposable polynomials $g \circ h$ ($\deg g, \deg h \ge 2$), zero-parameter first-kind Dickson
   polynomials $D_{n, 0}(X) = X^n$ ($n \ge 3$), and the Artin--Schreier boundary polynomial
   $X^p - X \in (\mathbb{Z}/p\mathbb{Z})[X]$ ($p \ge 3$).
3. **Fried--Turnwald absolute irreducibility theorem and corollaries**:
   the universe-polymorphic theorem `Polynomial.isAbsolutelyIrreducible_bivariateDiffQuotient`
   and its consequences over prime fields $\mathbb{Z}/p\mathbb{Z}$, for irreducibility in
   $F[X_0, X_1]$, and for geometric integrality of the affine hypersurface scheme
   $V(\phi_f) \to \mathrm{Spec}(F)$.

## Main declarations

* `Polynomial.bivariateDiffQuotient`, `Polynomial.bivariateDiffQuotient_def`,
  `Polynomial.sub_X_mul_bivariateDiffQuotient`,
  `Polynomial.eq_bivariateDiffQuotient_of_sub_X_mul_eq`,
  `Polynomial.eval_same_bivariateDiffQuotient`, `Polynomial.totalDegree_bivariateDiffQuotient`,
  `Polynomial.bivariateDiffQuotient_mul`, `Polynomial.bivariateDiffQuotient_comp`,
  `Polynomial.bivariateDiffQuotient_dvd_bivariateDiffQuotient_comp`.
* `MvPolynomial.isAbsolutelyIrreducible_of_totalDegree_eq_one`,
  `Polynomial.isGeometricallyIntegralVarietyOver_affineHypersurface_bivariateDiffQuotient_iff`,
  `Polynomial.isAbsolutelyIrreducible_bivariateDiffQuotient_of_natDegree_eq_two`,
  `Polynomial.isAbsolutelyIrreducible_bivariateDiffQuotient_X_sq_add_X`,
  `Polynomial.isGeometricallyIntegralVarietyOver_bivariateDiffQuotient_of_natDegree_eq_two`.
* `MvPolynomial.not_isAbsolutelyIrreducible_of_isHomogeneous_of_card_le_two`,
  `Polynomial.not_irreducible_bivariateDiffQuotient_comp`,
  `Polynomial.not_isAbsolutelyIrreducible_bivariateDiffQuotient_comp`,
  `Polynomial.not_isGeometricallyIntegralVarietyOver_bivariateDiffQuotient_comp`,
  `Polynomial.isHomogeneous_bivariateDiffQuotient_X_pow`,
  `Polynomial.not_isAbsolutelyIrreducible_bivariateDiffQuotient_X_pow`,
  `Polynomial.not_isAbsolutelyIrreducible_bivariateDiffQuotient_dickson_zero`,
  `Polynomial.not_isGeometricallyIntegralVarietyOver_bivariateDiffQuotient_dickson_zero`,
  `Polynomial.bivariateDiffQuotient_X_pow_sub_X_zmod`,
  `Polynomial.not_irreducible_bivariateDiffQuotient_X_pow_sub_X_zmod`,
  `Polynomial.not_isAbsolutelyIrreducible_bivariateDiffQuotient_X_pow_sub_X_zmod`.
* `Polynomial.isAbsolutelyIrreducible_bivariateDiffQuotient`.
* `Polynomial.isAbsolutelyIrreducible_bivariateDiffQuotient_zmod`,
  `Polynomial.irreducible_bivariateDiffQuotient`,
  `Polynomial.isGeometricallyIntegralVarietyOver_affineHypersurface_bivariateDiffQuotient`.
-/

@[expose] public section

open scoped Polynomial

universe u

/-! ### 1. Under standard Lean axioms, bivariate difference quotient API and algebraic calculus -/

section BivariateDiffQuotient

namespace Polynomial

/-- For a univariate polynomial $f = \sum_m c_m X^m \in R[X]$ over a commutative semiring $R$,
`Polynomial.bivariateDiffQuotient f` is the bivariate difference quotient
$\sum_m c_m \sum_{i = 0}^{m - 1} X_0^i X_1^{m - 1 - i} \in R[X_0, X_1]$. -/
noncomputable def bivariateDiffQuotient {R : Type*} [CommSemiring R] (f : R[X]) :
    MvPolynomial (Fin 2) R :=
  f.sum fun m c ↦ MvPolynomial.C c * ∑ i ∈ Finset.range m,
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (m - 1 - i)

/-- Definitional unfolding of `Polynomial.bivariateDiffQuotient`. -/
lemma bivariateDiffQuotient_def {R : Type*} [CommSemiring R] (f : R[X]) :
    f.bivariateDiffQuotient =
      f.sum fun m c ↦ MvPolynomial.C c * ∑ i ∈ Finset.range m,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (m - 1 - i) := rfl

@[simp, grind =]
lemma bivariateDiffQuotient_zero {R : Type*} [CommSemiring R] :
    (0 : R[X]).bivariateDiffQuotient = 0 := by simp [bivariateDiffQuotient]

@[simp, grind =]
lemma bivariateDiffQuotient_C {R : Type*} [CommSemiring R] (a : R) :
    (C a).bivariateDiffQuotient = 0 := by simp [bivariateDiffQuotient]

@[simp, grind =]
lemma bivariateDiffQuotient_monomial {R : Type*} [CommSemiring R] (m : ℕ) (c : R) :
    (monomial m c).bivariateDiffQuotient =
      MvPolynomial.C c *
        ∑ i ∈ Finset.range m,
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (m - 1 - i) := by
  simp [bivariateDiffQuotient, sum_monomial_index]

@[simp, grind =]
lemma bivariateDiffQuotient_X {R : Type*} [CommSemiring R] :
    (X : R[X]).bivariateDiffQuotient = 1 := by
  rw [← monomial_one_one_eq_X, bivariateDiffQuotient_monomial]; simp

@[simp, grind =]
lemma bivariateDiffQuotient_X_pow {R : Type*} [CommSemiring R] (m : ℕ) :
    (X ^ m : R[X]).bivariateDiffQuotient =
      ∑ i ∈ Finset.range m,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (m - 1 - i) := by
  rw [← monomial_one_right_eq_X_pow, bivariateDiffQuotient_monomial]; simp

@[simp, grind =]
lemma bivariateDiffQuotient_add {R : Type*} [CommSemiring R] (f g : R[X]) :
    (f + g).bivariateDiffQuotient = f.bivariateDiffQuotient + g.bivariateDiffQuotient := by
  refine sum_add_index f g _ (fun _ ↦ by simp) fun _ _ _ ↦ ?_
  rw [MvPolynomial.C_add, add_mul]

@[simp, grind =]
lemma bivariateDiffQuotient_C_mul {R : Type*} [CommSemiring R] (a : R) (f : R[X]) :
    (C a * f).bivariateDiffQuotient = MvPolynomial.C a * f.bivariateDiffQuotient := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial m c =>
    rw [C_mul_monomial, bivariateDiffQuotient_monomial, bivariateDiffQuotient_monomial,
      map_mul, mul_assoc]

@[simp, grind =]
lemma bivariateDiffQuotient_smul {R : Type*} [CommSemiring R] (a : R) (f : R[X]) :
    (a • f).bivariateDiffQuotient = a • f.bivariateDiffQuotient := by
  rw [smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, bivariateDiffQuotient_C_mul]

@[simp, grind =]
lemma map_bivariateDiffQuotient {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : R[X]) :
    MvPolynomial.map φ f.bivariateDiffQuotient = (f.map φ).bivariateDiffQuotient := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq]
  | monomial m c => simp [Polynomial.map_monomial, bivariateDiffQuotient_monomial, map_sum]

@[simp, grind =]
lemma bivariateDiffQuotient_neg {R : Type*} [CommRing R] (f : R[X]) :
    (-f).bivariateDiffQuotient = -f.bivariateDiffQuotient := by
  rw [← neg_one_smul R f, bivariateDiffQuotient_smul, neg_one_smul]

@[simp, grind =]
lemma bivariateDiffQuotient_sub {R : Type*} [CommRing R] (f g : R[X]) :
    (f - g).bivariateDiffQuotient = f.bivariateDiffQuotient - g.bivariateDiffQuotient := by
  rw [sub_eq_add_neg, bivariateDiffQuotient_add, bivariateDiffQuotient_neg, sub_eq_add_neg]

/-- **Difference-Quotient Factorization Identity**: over any commutative ring $R$,
$(X_0 - X_1) \cdot \phi_f(X_0, X_1) = f(X_0) - f(X_1)$ in $R[X_0, X_1]$. -/
theorem sub_X_mul_bivariateDiffQuotient {R : Type*} [CommRing R] (f : R[X]) :
    (MvPolynomial.X 0 - MvPolynomial.X 1) * f.bivariateDiffQuotient =
      aeval (MvPolynomial.X 0) f - aeval (MvPolynomial.X 1) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [bivariateDiffQuotient_add, mul_add, hp, hq, map_add, map_add]; ring
  | monomial m c =>
    rw [bivariateDiffQuotient_monomial, aeval_monomial, aeval_monomial, MvPolynomial.algebraMap_eq]
    calc
      (MvPolynomial.X 0 - MvPolynomial.X 1) *
          (MvPolynomial.C c *
            ∑ i ∈ Finset.range m,
              (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i *
                (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (m - 1 - i))
        = MvPolynomial.C c *
            ((∑ i ∈ Finset.range m,
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i *
                  (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (m - 1 - i)) *
              (MvPolynomial.X 0 - MvPolynomial.X 1)) := by ring
      _ = MvPolynomial.C c * (MvPolynomial.X 0 ^ m - MvPolynomial.X 1 ^ m) := by
          rw [geom_sum₂_mul]
      _ = MvPolynomial.C c * MvPolynomial.X 0 ^ m -
            MvPolynomial.C c * MvPolynomial.X 1 ^ m := by ring

/-- Over any integral domain $R$, $\phi_f(X_0, X_1)$ is uniquely characterized by
$(X_0 - X_1) \cdot Q = f(X_0) - f(X_1)$. -/
theorem eq_bivariateDiffQuotient_of_sub_X_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} {Q : MvPolynomial (Fin 2) R}
    (hQ : (MvPolynomial.X 0 - MvPolynomial.X 1) * Q =
      aeval (MvPolynomial.X 0) f - aeval (MvPolynomial.X 1) f) :
    Q = f.bivariateDiffQuotient := by
  have hne : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp at hev
  exact mul_left_cancel₀ hne (hQ.trans (sub_X_mul_bivariateDiffQuotient f).symm)

/-- Evaluating $\phi_f(X_0, X_1)$ on the diagonal $(x, x)$ gives the formal derivative $f'(x)$. -/
@[simp, grind =]
theorem eval_same_bivariateDiffQuotient {R : Type*} [CommSemiring R] (f : R[X]) (x : R) :
    MvPolynomial.eval ![x, x] f.bivariateDiffQuotient = f.derivative.eval x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m c =>
    rcases m with _ | k
    · simp
    · rw [bivariateDiffQuotient_monomial, derivative_monomial]
      simp only [map_mul, MvPolynomial.eval_C, map_sum, map_pow, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_monomial]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          x ^ i * x ^ (k + 1 - 1 - i) = x ^ k := fun i hi ↦ by
        rw [← pow_add]; congr 1
        have hi' : i < k + 1 := Finset.mem_range.mp hi
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.add_sub_cancel]
      ring

end Polynomial

end BivariateDiffQuotient

section BivariateDiffQuotientDegreeAndRules

namespace Polynomial

/-- Over any commutative semiring $R$, `f.bivariateDiffQuotient.totalDegree ≤ f.natDegree - 1`. -/
theorem totalDegree_bivariateDiffQuotient_le {R : Type*} [CommSemiring R] (f : R[X]) :
    f.bivariateDiffQuotient.totalDegree ≤ f.natDegree - 1 := by
  rw [bivariateDiffQuotient_def, sum_def]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  have hm_le : m ≤ f.natDegree := le_natDegree_of_mem_supp m hm
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi ↦ ?_)
  have hi_lt : i < m := Finset.mem_range.mp hi
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hpow : ∀ (j : Fin 2) (e : ℕ),
      ((MvPolynomial.X j : MvPolynomial (Fin 2) R) ^ e).totalDegree ≤ e := fun j e ↦ by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [MvPolynomial.X]
    have h1 : (MvPolynomial.monomial (Finsupp.single j 1) (1 : R)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left e h1).trans (by omega)
  have h0 := hpow 0 i
  have h1 := hpow 1 (m - 1 - i)
  omega

/-- Over any commutative semiring $R$,
`f.bivariateDiffQuotient.totalDegree = f.natDegree - 1`. -/
@[simp, grind =]
theorem totalDegree_bivariateDiffQuotient {R : Type*} [CommSemiring R] (f : R[X]) :
    f.bivariateDiffQuotient.totalDegree = f.natDegree - 1 := by
  apply le_antisymm (totalDegree_bivariateDiffQuotient_le f)
  rcases le_or_gt f.natDegree 1 with hle | hgt
  · omega
  · have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hgt
    have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    set d := f.natDegree - 1
    have hcoeff : f.bivariateDiffQuotient.coeff (Finsupp.single 0 d) = f.coeff f.natDegree := by
      rw [bivariateDiffQuotient_def, sum_def, MvPolynomial.coeff_sum,
        Finset.sum_eq_single f.natDegree]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
        · have hsub : f.natDegree - 1 - d = 0 := by omega
          rw [hsub, pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
        · intro i hi hid
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          apply hid
          have h0 := DFunLike.congr_fun heq 0
          have h01 : (Finsupp.single (1 : Fin 2) (f.natDegree - 1 - i)) 0 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, h01, add_zero] at h0
          exact h0
        · intro hd_mem
          exact False.elim (hd_mem (Finset.mem_range.mpr (by omega)))
      · intro m hm hmn
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        have hsum0 :
            ∑ i ∈ Finset.range m,
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i *
                (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (m - 1 - i)).coeff
                (Finsupp.single 0 d) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi_lt : i < m := Finset.mem_range.mp hi
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          have h0 := DFunLike.congr_fun heq 0
          have h1 := DFunLike.congr_fun heq 1
          have h01 : (Finsupp.single (1 : Fin 2) (m - 1 - i)) 0 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h10 : (Finsupp.single (0 : Fin 2) i) 1 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h10d : (Finsupp.single (0 : Fin 2) d) 1 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, h01, h10, h10d,
            add_zero, zero_add] at h0 h1
          have hm_le : m ≤ f.natDegree := le_natDegree_of_mem_supp m hm
          omega
        rw [hsum0, mul_zero]
      · intro hmem
        exact False.elim (hmem (mem_support_iff.mpr hlead))
    have hsupp : Finsupp.single (0 : Fin 2) d ∈ f.bivariateDiffQuotient.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ hlead)
    have hle := MvPolynomial.le_totalDegree hsupp
    rwa [Finsupp.sum_single_index rfl] at hle

/-- Over any field $F$, every multivariate polynomial of total degree $1$ is geometrically
irreducible (`MvPolynomial.IsAbsolutelyIrreducible`). -/
theorem _root_.MvPolynomial.isAbsolutelyIrreducible_of_totalDegree_eq_one {F σ : Type*} [Field F]
    {P : MvPolynomial σ F} (hP : P.totalDegree = 1) :
    P.IsAbsolutelyIrreducible := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff]
  set Q := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) P
  have hQ : Q.totalDegree = 1 := by rw [MvPolynomial.totalDegree_map_algebraMap, hP]
  refine MvPolynomial.irreducible_of_totalDegree_eq_one hQ fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    have hQ0 : Q = 0 := by ext m; exact zero_dvd_iff.mp (hx m)
    simp [hQ0] at hQ
  · exact IsUnit.mk0 x hx0

/-- **Scheme-theoretic variety criterion for difference quotients**: over any field $F$ and for any
polynomial $f \in F[X]$ of degree $\deg(f) \ge 2$, the affine hypersurface scheme
$V(\phi_f) \to \mathrm{Spec}(F)$ is a geometrically integral variety over $F$ if and only if
$\phi_f(X_0, X_1)$ is geometrically irreducible. -/
theorem isGeometricallyIntegralVarietyOver_affineHypersurface_bivariateDiffQuotient_iff
    {F : Type} [Field F] {f : F[X]} (hf : 2 ≤ f.natDegree) :
    (AlgebraicGeometry.affineHypersurface
      f.bivariateDiffQuotient).IsGeometricallyIntegralVarietyOver F ↔
      f.bivariateDiffQuotient.IsAbsolutelyIrreducible := by
  have hne : f.bivariateDiffQuotient ≠ 0 := fun h0 ↦ by
    have hdeg := totalDegree_bivariateDiffQuotient f
    rw [h0, MvPolynomial.totalDegree_zero] at hdeg
    omega
  exact AlgebraicGeometry.affineHypersurface.isGeometricallyIntegralVarietyOver_iff hne

/-- **Unconditional Quadratic Base Case of Fried--Turnwald**: over any field $F$, every polynomial
$f \in F[X]$ of degree $2$ has a geometrically irreducible difference quotient. -/
theorem isAbsolutelyIrreducible_bivariateDiffQuotient_of_natDegree_eq_two {F : Type*} [Field F]
    {f : F[X]} (hf : f.natDegree = 2) :
    f.bivariateDiffQuotient.IsAbsolutelyIrreducible := by
  apply MvPolynomial.isAbsolutelyIrreducible_of_totalDegree_eq_one
  rw [totalDegree_bivariateDiffQuotient, hf]

/-- **Scheme-theoretic Quadratic Base Case**: over any field $F$, every polynomial $f \in F[X]$ of
degree $2$ cuts out a geometrically integral affine plane variety $V(\phi_f)$ over $F$. -/
theorem isGeometricallyIntegralVarietyOver_bivariateDiffQuotient_of_natDegree_eq_two
    {F : Type} [Field F] {f : F[X]} (hf : f.natDegree = 2) :
    (AlgebraicGeometry.affineHypersurface
      f.bivariateDiffQuotient).IsGeometricallyIntegralVarietyOver F :=
  (isGeometricallyIntegralVarietyOver_affineHypersurface_bivariateDiffQuotient_iff
    (by omega)).mpr (isAbsolutelyIrreducible_bivariateDiffQuotient_of_natDegree_eq_two hf)

/-- Concrete nontrivial base-case witness: over every field $F$, the quadratic polynomial
$X^2 + X \in F[X]$ has geometrically irreducible difference quotient $\phi_{X^2 + X}$. -/
theorem isAbsolutelyIrreducible_bivariateDiffQuotient_X_sq_add_X (F : Type*) [Field F] :
    (X ^ 2 + X : F[X]).bivariateDiffQuotient.IsAbsolutelyIrreducible := by
  apply isAbsolutelyIrreducible_bivariateDiffQuotient_of_natDegree_eq_two
  exact (natDegree_add_eq_left_of_natDegree_lt (by simp)).trans (natDegree_X_pow 2)

/-- **Product Rule for Bivariate Difference Quotients**: over an integral domain $R$,
$\phi_{p q}(X_0, X_1) = p(X_0)\,\phi_q(X_0, X_1) + \phi_p(X_0, X_1)\,q(X_1)$. -/
theorem bivariateDiffQuotient_mul {R : Type*} [CommRing R] [IsDomain R] (p q : R[X]) :
    (p * q).bivariateDiffQuotient =
      aeval (MvPolynomial.X 0) p * q.bivariateDiffQuotient +
        p.bivariateDiffQuotient * aeval (MvPolynomial.X 1) q := by
  symm
  apply eq_bivariateDiffQuotient_of_sub_X_mul_eq
  calc
    (MvPolynomial.X 0 - MvPolynomial.X 1) *
        (aeval (MvPolynomial.X 0) p * q.bivariateDiffQuotient +
          p.bivariateDiffQuotient * aeval (MvPolynomial.X 1) q)
      = aeval (MvPolynomial.X 0) p *
          ((MvPolynomial.X 0 - MvPolynomial.X 1) * q.bivariateDiffQuotient) +
          ((MvPolynomial.X 0 - MvPolynomial.X 1) * p.bivariateDiffQuotient) *
            aeval (MvPolynomial.X 1) q := by ring
    _ = aeval (MvPolynomial.X 0) p * (aeval (MvPolynomial.X 0) q - aeval (MvPolynomial.X 1) q) +
          (aeval (MvPolynomial.X 0) p - aeval (MvPolynomial.X 1) p) *
            aeval (MvPolynomial.X 1) q := by
        rw [sub_X_mul_bivariateDiffQuotient q, sub_X_mul_bivariateDiffQuotient p]
    _ = aeval (MvPolynomial.X 0) (p * q) - aeval (MvPolynomial.X 1) (p * q) := by
        rw [map_mul, map_mul]; ring

/-- **Composition Chain Rule for Bivariate Difference Quotients**: over an integral domain $R$,
$\phi_{g \circ h}(X_0, X_1) = \phi_h(X_0, X_1) \cdot \phi_g(h(X_0), h(X_1))$. -/
theorem bivariateDiffQuotient_comp {R : Type*} [CommRing R] [IsDomain R] (g h : R[X]) :
    (g.comp h).bivariateDiffQuotient =
      h.bivariateDiffQuotient *
        MvPolynomial.aeval
          (![aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) h,
             aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) h])
          g.bivariateDiffQuotient := by
  symm
  apply eq_bivariateDiffQuotient_of_sub_X_mul_eq
  let v : Fin 2 → MvPolynomial (Fin 2) R :=
    ![aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) h,
      aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) h]
  have hsub := congrArg (MvPolynomial.aeval v) (sub_X_mul_bivariateDiffQuotient g)
  simp only [v, map_mul, map_sub, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hsub
  have haeval_comp : ∀ (q : R[X]) (i : Fin 2),
      MvPolynomial.aeval v (aeval (MvPolynomial.X i : MvPolynomial (Fin 2) R) q) =
        aeval (MvPolynomial.X i : MvPolynomial (Fin 2) R) (q.comp h) := fun q i ↦ by
    refine Polynomial.induction_on' q
      (fun p₁ p₂ hp₁ hp₂ ↦ by rw [add_comp, map_add, map_add, map_add, hp₁, hp₂]) fun m c ↦ ?_
    rw [monomial_comp, aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X, aeval_mul, aeval_C,
      MvPolynomial.algebraMap_eq, map_pow]
    fin_cases i <;> simp [v]
  calc
    (MvPolynomial.X 0 - MvPolynomial.X 1) *
        (h.bivariateDiffQuotient * MvPolynomial.aeval v g.bivariateDiffQuotient)
      = ((MvPolynomial.X 0 - MvPolynomial.X 1) * h.bivariateDiffQuotient) *
          MvPolynomial.aeval v g.bivariateDiffQuotient := by ring
    _ = (aeval (MvPolynomial.X 0) h - aeval (MvPolynomial.X 1) h) *
          MvPolynomial.aeval v g.bivariateDiffQuotient := by
        rw [sub_X_mul_bivariateDiffQuotient h]
    _ = aeval (MvPolynomial.X 0) (g.comp h) - aeval (MvPolynomial.X 1) (g.comp h) := by
        rw [hsub, haeval_comp g 0, haeval_comp g 1]

/-- Over an integral domain $R$, $\phi_h(X_0, X_1)$ divides $\phi_{g \circ h}(X_0, X_1)$. -/
theorem bivariateDiffQuotient_dvd_bivariateDiffQuotient_comp {R : Type*} [CommRing R] [IsDomain R]
    (g h : R[X]) :
    h.bivariateDiffQuotient ∣ (g.comp h).bivariateDiffQuotient :=
  ⟨_, bivariateDiffQuotient_comp g h⟩

end Polynomial

end BivariateDiffQuotientDegreeAndRules

/-! ### 2. Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section FriedTurnwaldCounterexamples

/-- Over any field $F$, a homogeneous polynomial $P \in F[X_\sigma]$ of degree $d \ge 2$ in at most
two variables ($|\sigma| \le 2$) is never geometrically irreducible. -/
theorem MvPolynomial.not_isAbsolutelyIrreducible_of_isHomogeneous_of_card_le_two
    {F σ : Type*} [Field F] [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {P : MvPolynomial σ F} {d : ℕ} (hP : P.IsHomogeneous d) (hd : 2 ≤ d) :
    ¬ P.IsAbsolutelyIrreducible := by
  intro habs
  have hP_deg : P.totalDegree = d := hP.totalDegree habs.ne_zero
  interval_cases hcard : Fintype.card σ
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hcard
    have hdeg0 : P.totalDegree = 0 := by
      simp [MvPolynomial.totalDegree, Subsingleton.elim _ (0 : σ →₀ ℕ)]
    omega
  · let e : σ ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
    have hQ_abs : (MvPolynomial.rename e P).IsAbsolutelyIrreducible :=
      MvPolynomial.isAbsolutelyIrreducible_rename_iff.mpr habs
    have hQ_deg : (MvPolynomial.rename e P).totalDegree = d :=
      hP.rename_isHomogeneous.totalDegree hQ_abs.ne_zero
    have hQ_deg1 : (MvPolynomial.rename e P).totalDegree = 1 :=
      MvPolynomial.isAbsolutelyIrreducible_iff_totalDegree_eq_one.mp hQ_abs
    omega
  · let e : σ ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
    set Q : MvPolynomial (Fin 2) F := MvPolynomial.rename e P
    have hQ_abs : Q.IsAbsolutelyIrreducible :=
      MvPolynomial.isAbsolutelyIrreducible_rename_iff.mpr habs
    have hQ_hom : Q.IsHomogeneous d := hP.rename_isHomogeneous
    have hQ_deg : Q.totalDegree = d := hQ_hom.totalDegree hQ_abs.ne_zero
    by_cases hcoeff0 : Q.coeff (Finsupp.single 0 d) = 0
    · have hdvd : MvPolynomial.X (1 : Fin 2) ∣ Q := by
        rw [Q.as_sum]
        refine Finset.dvd_sum fun s hs ↦ ?_
        have hs_deg : s 0 + s 1 = d := by
          have h1 := hQ_hom (MvPolynomial.mem_support_iff.mp hs)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
          simpa [Fin.sum_univ_two] using h1
        have hs1 : 1 ≤ s 1 := by
          by_contra h0
          have hs_eq : s = Finsupp.single 0 d := by
            ext i; fin_cases i <;> simp <;> omega
          exact MvPolynomial.mem_support_iff.mp hs (hs_eq ▸ hcoeff0)
        refine ⟨MvPolynomial.monomial (s - Finsupp.single 1 1) (Q.coeff s), ?_⟩
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hs1)]
      rcases hdvd with ⟨R, hR⟩
      have hprod_ne : MvPolynomial.X (1 : Fin 2) * R ≠ 0 := hR ▸ hQ_abs.ne_zero
      have hsum : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree +
          R.totalDegree = d := by
        rw [← MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hprod_ne)
          (right_ne_zero_of_mul hprod_ne), ← hR, hQ_deg]
      have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree = 1 :=
        MvPolynomial.totalDegree_X 1
      rcases hQ_abs.irreducible.isUnit_or_isUnit hR with hu | hu <;>
        · have h0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega
    · have hndvd : ¬ MvPolynomial.X (1 : Fin 2) ∣ Q := by
        rintro ⟨R, hR⟩
        apply hcoeff0
        rw [hR, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
        have hnotle : ¬ Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 d := by
          rw [Finsupp.single_le_iff]; simp
        simp [hnotle]
      have hdehom_coeff :
          (TauCeti.dehomogenize (1 : Fin 2) Q).coeff (Finsupp.single 0 d) ≠ 0 := by
        rwa [TauCeti.coeff_dehomogenize_single hQ_hom (1 : Fin 2) (0 : Fin 1)]
      have hdehom_deg : d ≤ (TauCeti.dehomogenize (1 : Fin 2) Q).totalDegree := by
        simpa using MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hdehom_coeff)
      have hdehom_eq1 : (TauCeti.dehomogenize (1 : Fin 2) Q).totalDegree = 1 :=
        MvPolynomial.isAbsolutelyIrreducible_iff_totalDegree_eq_one.mp
          ((MvPolynomial.isAbsolutelyIrreducible_dehomogenize_iff hQ_hom hndvd).mpr hQ_abs)
      omega

namespace Polynomial

/-- **Counterexample 1 (Decomposable Polynomials)**: over any field $F$, if $\deg(g), \deg(h) \ge
2$, then $\phi_{g \circ h}(X_0, X_1)$ is reducible in $F[X_0, X_1]$. -/
theorem not_irreducible_bivariateDiffQuotient_comp {F : Type*} [Field F] {g h : F[X]}
    (hg : 2 ≤ g.natDegree) (hh : 2 ≤ h.natDegree) :
    ¬ Irreducible (g.comp h).bivariateDiffQuotient := by
  intro hirr
  have hdeg_tot :
      (g.comp h).bivariateDiffQuotient.totalDegree = g.natDegree * h.natDegree - 1 := by
    rw [totalDegree_bivariateDiffQuotient, natDegree_comp]
  have hh_deg : h.bivariateDiffQuotient.totalDegree = h.natDegree - 1 :=
    totalDegree_bivariateDiffQuotient h
  set Q :=
    MvPolynomial.aeval (![aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) h,
      aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) h]) g.bivariateDiffQuotient
  have hfac : (g.comp h).bivariateDiffQuotient = h.bivariateDiffQuotient * Q :=
    bivariateDiffQuotient_comp g h
  have hprod_ne : h.bivariateDiffQuotient * Q ≠ 0 := hfac ▸ hirr.ne_zero
  have hsum_deg : h.bivariateDiffQuotient.totalDegree + Q.totalDegree =
      g.natDegree * h.natDegree - 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hprod_ne)
      (right_ne_zero_of_mul hprod_ne), ← hfac, hdeg_tot]
  have hgt_prod : h.natDegree < g.natDegree * h.natDegree := by nlinarith
  rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
    · have h0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega

/-- **Counterexample 1 (Geometric Reducibility of Decomposable Difference Quotients)**: over any
field $F$, if $\deg(g), \deg(h) \ge 2$, then $\phi_{g \circ h}$ is not geometrically irreducible.
-/
theorem not_isAbsolutelyIrreducible_bivariateDiffQuotient_comp {F : Type*} [Field F] {g h : F[X]}
    (hg : 2 ≤ g.natDegree) (hh : 2 ≤ h.natDegree) :
    ¬ (g.comp h).bivariateDiffQuotient.IsAbsolutelyIrreducible :=
  fun habs ↦ not_irreducible_bivariateDiffQuotient_comp hg hh habs.irreducible

/-- **Counterexample 1 (Variety Failure for Decomposable Polynomials)**: over any field $F$, if
$\deg(g), \deg(h) \ge 2$, then $V(\phi_{g \circ h}) \subseteq \mathbb{A}^2_F$ is not a
geometrically integral variety over $F$. -/
theorem not_isGeometricallyIntegralVarietyOver_bivariateDiffQuotient_comp {F : Type} [Field F]
    {g h : F[X]} (hg : 2 ≤ g.natDegree) (hh : 2 ≤ h.natDegree) :
    ¬ (AlgebraicGeometry.affineHypersurface
      (g.comp h).bivariateDiffQuotient).IsGeometricallyIntegralVarietyOver F := by
  have hdeg : 2 ≤ (g.comp h).natDegree := by rw [natDegree_comp]; nlinarith
  rw [isGeometricallyIntegralVarietyOver_affineHypersurface_bivariateDiffQuotient_iff hdeg]
  exact not_isAbsolutelyIrreducible_bivariateDiffQuotient_comp hg hh

/-- For $n \ge 1$, the difference quotient of $X^n$ is homogeneous of total degree $n - 1$. -/
theorem isHomogeneous_bivariateDiffQuotient_X_pow {R : Type*} [CommSemiring R] {n : ℕ}
    (hn : 1 ≤ n) :
    ((X ^ n : R[X]).bivariateDiffQuotient).IsHomogeneous (n - 1) := by
  rw [bivariateDiffQuotient_X_pow]
  refine MvPolynomial.IsHomogeneous.sum _ _ (n - 1) fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have h0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ i).IsHomogeneous i := by
    simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow i
  have h1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (n - 1 - i)).IsHomogeneous
      (n - 1 - i) := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (n - 1 - i)
  have hsum : i + (n - 1 - i) = n - 1 := by omega
  simpa [hsum] using h0.mul h1

/-- **Counterexample 2 (Pure Powers)**: over any field $F$ and $n \ge 3$, $\phi_{X^n}$ is
homogeneous of degree $n - 1 \ge 2$ in two variables and is not geometrically irreducible. -/
theorem not_isAbsolutelyIrreducible_bivariateDiffQuotient_X_pow {F : Type*} [Field F] {n : ℕ}
    (hn : 3 ≤ n) :
    ¬ ((X ^ n : F[X]).bivariateDiffQuotient).IsAbsolutelyIrreducible :=
  MvPolynomial.not_isAbsolutelyIrreducible_of_isHomogeneous_of_card_le_two
    (by simp) (isHomogeneous_bivariateDiffQuotient_X_pow (by omega)) (by omega)

/-- **Counterexample 2 (Dickson Polynomial Sharpness)**: over any field $F$ and $n \ge 3$, the
first-kind Dickson polynomial $D_{n, 0}(X) \in F[X]$ has a geometrically reducible difference
quotient, showing that the non-Dickson hypothesis in Fried--Turnwald cannot be omitted. -/
theorem not_isAbsolutelyIrreducible_bivariateDiffQuotient_dickson_zero {F : Type*} [Field F]
    {n : ℕ} (hn : 3 ≤ n) :
    ¬ ((dickson 1 (0 : F) n).bivariateDiffQuotient).IsAbsolutelyIrreducible := by
  rw [dickson_one_zero_eq_X_pow (by omega)]
  exact not_isAbsolutelyIrreducible_bivariateDiffQuotient_X_pow hn

/-- **Counterexample 2 (Variety Failure for Dickson Polynomials)**: over any field $F$ and
$n \ge 3$, $V(\phi_{D_{n, 0}}) \subseteq \mathbb{A}^2_F$ is not a geometrically integral variety
over $F$. -/
theorem not_isGeometricallyIntegralVarietyOver_bivariateDiffQuotient_dickson_zero {F : Type}
    [Field F] {n : ℕ} (hn : 3 ≤ n) :
    ¬ (AlgebraicGeometry.affineHypersurface
      (dickson 1 (0 : F) n).bivariateDiffQuotient).IsGeometricallyIntegralVarietyOver F := by
  have hdeg : 2 ≤ (dickson 1 (0 : F) n).natDegree := by
    rw [dickson_one_zero_eq_X_pow (by omega), natDegree_X_pow]; omega
  rw [isGeometricallyIntegralVarietyOver_affineHypersurface_bivariateDiffQuotient_iff hdeg]
  exact not_isAbsolutelyIrreducible_bivariateDiffQuotient_dickson_zero hn

/-- **Artin--Schreier Difference-Quotient Identity ($n = p$)**: over $\mathbb{Z}/p\mathbb{Z}$ for
prime $p$, $\phi_{X^p - X}(X_0, X_1) = (X_0 - X_1)^{p - 1} - 1$. -/
theorem bivariateDiffQuotient_X_pow_sub_X_zmod (p : ℕ) [Fact p.Prime] :
    ((X ^ p - X : (ZMod p)[X]).bivariateDiffQuotient) =
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (p - 1) - 1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  symm
  apply eq_bivariateDiffQuotient_of_sub_X_mul_eq
  calc
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) *
        ((MvPolynomial.X 0 - MvPolynomial.X 1) ^ (p - 1) - 1)
      = (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (1 + (p - 1)) -
          (MvPolynomial.X 0 - MvPolynomial.X 1) := by rw [mul_sub, mul_one, pow_add, pow_one]
    _ = (MvPolynomial.X 0 - MvPolynomial.X 1) ^ p -
          (MvPolynomial.X 0 - MvPolynomial.X 1) := by rw [Nat.add_sub_of_le hp1]
    _ = (MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ p) -
          (MvPolynomial.X 0 - MvPolynomial.X 1) := by rw [sub_pow_char]
    _ = aeval (MvPolynomial.X 0) (X ^ p - X : (ZMod p)[X]) -
          aeval (MvPolynomial.X 1) (X ^ p - X : (ZMod p)[X]) := by simp [map_sub, map_pow]; ring

/-- **Counterexample 3 (Characteristic Boundary $n = p$)**: for every prime $p \ge 3$, the
Artin--Schreier polynomial $X^p - X \in (\mathbb{Z}/p\mathbb{Z})[X]$ has reducible difference
quotient $(X_0 - X_1)^{p - 1} - 1$ over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem not_irreducible_bivariateDiffQuotient_X_pow_sub_X_zmod {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) :
    ¬ Irreducible ((X ^ p - X : (ZMod p)[X]).bivariateDiffQuotient) := by
  rw [bivariateDiffQuotient_X_pow_sub_X_zmod]
  intro hirr
  set L : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 0 - MvPolynomial.X 1
  set m : ℕ := p - 1
  have hfac : L ^ m - 1 =
      (L - 1) *
        ∑ i ∈ Finset.range m, L ^ i * (1 : MvPolynomial (Fin 2) (ZMod p)) ^ (m - 1 - i) := by
    have hg := geom_sum₂_mul L (1 : MvPolynomial (Fin 2) (ZMod p)) m
    rw [one_pow] at hg; rw [← hg, mul_comm]
  set Q : MvPolynomial (Fin 2) (ZMod p) :=
    ∑ i ∈ Finset.range m, L ^ i * (1 : MvPolynomial (Fin 2) (ZMod p)) ^ (m - 1 - i)
  have hprod_ne : (L - 1) * Q ≠ 0 := hfac ▸ hirr.ne_zero
  have hL1_deg : (L - 1).totalDegree = 1 := by
    apply le_antisymm
    · have hL_le : L.totalDegree ≤ 1 := by
        dsimp only [L]; rw [sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        rw [MvPolynomial.totalDegree_neg]; simp
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le hL_le ?_)
      have hneg1 : (-1 : MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.C (-1) := by simp
      rw [hneg1, MvPolynomial.totalDegree_C]; omega
    · by_contra! hlt
      have h0 : (L - 1).totalDegree = 0 := by omega
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hev0 := congrArg (MvPolynomial.eval ![0, 0]) hc
      have hev1 := congrArg (MvPolynomial.eval ![1, 0]) hc
      simp only [L, map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_one, MvPolynomial.eval_C, sub_self, zero_sub] at hev0 hev1
      exact one_ne_zero (by linear_combination hev1 - hev0)
  have hLm1_deg : (L ^ m - 1).totalDegree = m := by
    rw [← bivariateDiffQuotient_X_pow_sub_X_zmod, totalDegree_bivariateDiffQuotient]
    have hdeg_p : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
      (natDegree_sub_eq_left_of_natDegree_lt (by simpa using (by omega : 1 < p))).trans (by simp)
    rw [hdeg_p]
  have hsum : (L - 1).totalDegree + Q.totalDegree = m := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hprod_ne)
      (right_ne_zero_of_mul hprod_ne), ← hfac, hLm1_deg]
  rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
    · have h0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega

/-- Geometric reducibility form of Counterexample 3 at the characteristic boundary $n = p \ge 3$. -/
theorem not_isAbsolutelyIrreducible_bivariateDiffQuotient_X_pow_sub_X_zmod {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) :
    ¬ ((X ^ p - X : (ZMod p)[X]).bivariateDiffQuotient).IsAbsolutelyIrreducible :=
  fun habs ↦ not_irreducible_bivariateDiffQuotient_X_pow_sub_X_zmod hp3 habs.irreducible

end Polynomial

end FriedTurnwaldCounterexamples

/-! ### 3. Fried--Turnwald absolute irreducibility theorem and corollaries -/

section FriedTurnwaldTheorem

namespace Polynomial

/-- **Fried--Turnwald Difference-Quotient Absolute Irreducibility Theorem**: for every field $F$
and every univariate polynomial $f \in F[X]$ of degree $n = \deg(f) > 4$ with either
$\mathrm{char}(F) = 0$ or $n < \mathrm{char}(F)$, if $f$ is indecomposable under polynomial
composition and not of the affine first-kind Dickson form $\alpha\, D_{n, a}(X + b) + c$
($\alpha \ne 0$), then the bivariate difference quotient $\phi_f(X_0, X_1)$ is geometrically
irreducible over $F$. -/
theorem isAbsolutelyIrreducible_bivariateDiffQuotient
    {F : Type u} [Field F] {f : F[X]}
    (hdeg : 4 < f.natDegree)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F)
    (hindec : ∀ g h : F[X], 2 ≤ g.natDegree → 2 ≤ h.natDegree → f ≠ g.comp h)
    (hdickson : ∀ α a b c : F, α ≠ 0 →
      f ≠ C α * (dickson 1 a f.natDegree).comp (X + C b) + C c) :
    f.bivariateDiffQuotient.IsAbsolutelyIrreducible := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff, map_bivariateDiffQuotient]
  let K := AlgebraicClosure F
  let fK : K[X] := f.map (algebraMap F K)
  have hdeg_eq : fK.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap F K).injective f
  have hdegK : 4 < fK.natDegree := by omega
  have hrc_eq : ringChar K = ringChar F := ringChar.eq_iff.mpr
    ⟨fun n => by
      rw [← map_natCast (algebraMap F K), map_eq_zero_iff _ (algebraMap F K).injective,
        ringChar.spec]⟩
  have hcharK : ringChar K = 0 ∨ fK.natDegree < ringChar K := by
    rw [hdeg_eq, hrc_eq]
    exact hchar
  have hnF : (f.natDegree : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ f.natDegree := (ringChar.spec F f.natDegree).mp h0
    rcases hchar with hrc | hlt
    · rw [hrc, zero_dvd_iff] at hdvd; omega
    · have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hindecK : ∀ g h : K[X], 2 ≤ g.natDegree → 2 ≤ h.natDegree → fK ≠ g.comp h := by
    intro g h hg hh heq
    obtain ⟨g₀, h₀, hg₀, hh₀, hf⟩ := indec_descent hnF hg hh heq
    exact hindec g₀ h₀ hg₀ hh₀ hf
  have hdicksonK : ∀ α a b c : K, α ≠ 0 →
      fK ≠ C α * (dickson 1 a fK.natDegree).comp (X + C b) + C c := by
    intro α a b c hα heq
    rw [hdeg_eq] at heq
    obtain ⟨α₀, a₀, b₀, c₀, hα₀, hf⟩ := dickson_descent (by omega) hnF hα heq
    exact hdickson α₀ a₀ b₀ c₀ hα₀ hf
  exact irreducible_bivariate_of_indec_of_not_dickson hdegK hcharK hindecK hdicksonK
    (sub_X_mul_bivariateDiffQuotient fK)

/-- Prime-field specialization of `Polynomial.isAbsolutelyIrreducible_bivariateDiffQuotient` over
$\mathbb{Z}/p\mathbb{Z}$ for indecomposable non-affine-Dickson polynomials of degree
$4 < \deg(f) < p$. -/
theorem isAbsolutelyIrreducible_bivariateDiffQuotient_zmod
    {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hdeg : 4 < f.natDegree) (hlt : f.natDegree < p)
    (hindec : ∀ g h : (ZMod p)[X], 2 ≤ g.natDegree → 2 ≤ h.natDegree → f ≠ g.comp h)
    (hdickson : ∀ α a b c : ZMod p, α ≠ 0 →
      f ≠ C α * (dickson 1 a f.natDegree).comp (X + C b) + C c) :
    f.bivariateDiffQuotient.IsAbsolutelyIrreducible :=
  isAbsolutelyIrreducible_bivariateDiffQuotient hdeg
    (Or.inr (by rwa [ZMod.ringChar_zmod_n])) hindec hdickson

/-- Irreducibility in $F[X_0, X_1]$ deduced from
`Polynomial.isAbsolutelyIrreducible_bivariateDiffQuotient`. -/
theorem irreducible_bivariateDiffQuotient
    {F : Type u} [Field F] {f : F[X]}
    (hdeg : 4 < f.natDegree)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F)
    (hindec : ∀ g h : F[X], 2 ≤ g.natDegree → 2 ≤ h.natDegree → f ≠ g.comp h)
    (hdickson : ∀ α a b c : F, α ≠ 0 →
      f ≠ C α * (dickson 1 a f.natDegree).comp (X + C b) + C c) :
    Irreducible f.bivariateDiffQuotient :=
  (isAbsolutelyIrreducible_bivariateDiffQuotient hdeg hchar hindec hdickson).irreducible

/-- Scheme-theoretic variety consequence of
`Polynomial.isAbsolutelyIrreducible_bivariateDiffQuotient`: under the Fried--Turnwald hypotheses,
the affine plane curve $V(\phi_f) \to \mathrm{Spec}(F)$ is a geometrically integral variety over
$F$. -/
theorem isGeometricallyIntegralVarietyOver_affineHypersurface_bivariateDiffQuotient
    {F : Type} [Field F] {f : F[X]}
    (hdeg : 4 < f.natDegree)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F)
    (hindec : ∀ g h : F[X], 2 ≤ g.natDegree → 2 ≤ h.natDegree → f ≠ g.comp h)
    (hdickson : ∀ α a b c : F, α ≠ 0 →
      f ≠ C α * (dickson 1 a f.natDegree).comp (X + C b) + C c) :
    (AlgebraicGeometry.affineHypersurface
      f.bivariateDiffQuotient).IsGeometricallyIntegralVarietyOver F :=
  (isGeometricallyIntegralVarietyOver_affineHypersurface_bivariateDiffQuotient_iff
    (by omega)).mpr (isAbsolutelyIrreducible_bivariateDiffQuotient hdeg hchar hindec hdickson)

end Polynomial

end FriedTurnwaldTheorem
