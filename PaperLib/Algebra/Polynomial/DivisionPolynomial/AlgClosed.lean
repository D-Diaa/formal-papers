module

public import PaperLib.Algebra.Field.Centralizer
public import PaperLib.Algebra.Polynomial.RightDivision
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.Quaternion.NormForm

import PaperLib.Algebra.DivisionRing.FrobeniusReal
import PaperLib.FieldTheory.IsRealClosed.ArtinSchreier
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Algebra.QuaternionBasis
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable
import TauCeti.Algebra.CentralSimple.Centralizer.Simple
import TauCeti.Algebra.Central.Quaternion
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.FieldTheory.RealClosure.QuadraticExtension

/-!
# Left Evaluation, Niven–Jacobson Theorem, and Baer's Algebraic Closure Theorem

Noncommutative left polynomial evaluation, coefficientwise conjugation, one-sided and central
algebraic closedness for division rings, the Niven–Jacobson theorem for Hamilton quaternions over
real closed fields, bounded-degree rigidity, Frobenius's theorem over real closed fields, and
Baer's characterization of finite-dimensional algebraically closed division algebras.

## Main definitions

* `PaperLib.Polynomial.evalLeft`, `PaperLib.Polynomial.starCoeff`: left evaluation & conjugation.
* `PaperLib.DivisionRing.IsRightAlgClosed`, `PaperLib.DivisionRing.IsLeftAlgClosed`,
  `PaperLib.DivisionRing.IsCentrallyAlgClosed`: one-sided and central algebraic closedness.
* `PaperLib.Quaternion.divisionRingOfIsRealClosed`: order-free division ring structure on `ℍ[F]`.

## Main results

* `PaperLib.Polynomial.exists_X_sub_C_mul_iff_evalLeft_eq_zero`,
  `PaperLib.Polynomial.starCoeff_mul`, `PaperLib.Polynomial.evalLeft_starCoeff_star`: left factor
  theorem and conjugation duality.
* `PaperLib.DivisionRing.isLeftAlgClosed_iff_isRightAlgClosed_mulOpposite`,
  `PaperLib.RingEquiv.isRightAlgClosed_iff`, `PaperLib.RingEquiv.isLeftAlgClosed_iff`,
  `PaperLib.RingEquiv.isCentrallyAlgClosed_iff`: opposite duality and isomorphism invariance.
* `PaperLib.Quaternion.isRightAlgClosed_of_isRealClosed`,
  `PaperLib.Quaternion.isLeftAlgClosed_of_isRealClosed`,
  `PaperLib.Quaternion.centralizer_singleton_eq_adjoin`,
  `PaperLib.Quaternion.isAlgClosed_centralizer_singleton`,
  `PaperLib.Quaternion.isCentrallyAlgClosed_of_isRealClosed`: Niven–Jacobson & centralizers.
* `PaperLib.Field.perfectField_of_bdd_irreducible_natDegree`,
  `PaperLib.Field.finiteDimensional_algebraicClosure_of_bdd_irreducible_natDegree`,
  `PaperLib.Field.isAlgClosed_or_isRealClosed_of_bdd_irreducible_natDegree`: bounded-degree fields.
* `PaperLib.DivisionRing.nonempty_algEquiv_quaternion_of_isRealClosed`,
  `PaperLib.DivisionRing.isRealClosed_and_nonempty_algEquiv_quaternion_of_forall_root_center`,
  `PaperLib.DivisionRing.nivenJacobsonBaer_tfae`: Frobenius, Baer, and Niven–Jacobson–Baer TFAE.
* `PaperLib.DivisionRing.isRightAlgClosed_complex`,
  `PaperLib.DivisionRing.not_isRightAlgClosed_real`,
  `PaperLib.DivisionRing.isCentrallyAlgClosed_complex`, `PaperLib.Quaternion.isRightAlgClosed_real`,
  `PaperLib.Quaternion.isLeftAlgClosed_real`, `PaperLib.Quaternion.isCentrallyAlgClosed_real`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, Springer (2001),
  `doi:10.1007/978-1-4419-8616-0`.
* P. M. Cohn, *Skew Fields*, Cambridge Univ. Press (1995), `doi:10.1017/cbo9781139087193`.
* I. Niven, *Equations in Quaternions*, Amer. Math. Monthly 48 (1941),
  `doi:10.1080/00029890.1941.11991158`.
* S. Eilenberg & I. Niven, *Bull. Amer. Math. Soc.* 50 (1944),
  `doi:10.1090/s0002-9904-1944-08125-1`.
* B. Gordon & T. S. Motzkin, *Trans. Amer. Math. Soc.* 116 (1965),
  `doi:10.1090/s0002-9947-1965-0195853-2`.
* T. Y. Lam & A. Leroy, *J. Pure Appl. Algebra* 186 (2003), `doi:10.1016/s0022-4049(03)00125-7`.
-/

public section

open scoped Quaternion

/-! ### 1. Left polynomial evaluation and conjugate involution -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section LeftEval

open MulOpposite

/-- Over a possibly noncommutative semiring `R`, left evaluation of `P : R[X]` at `a : R`
substitutes `X ↦ a` on the left of coefficients, sending `∑ i, c_i X^i` to `∑ i, a ^ i * c_i`. -/
@[expose]
noncomputable def evalLeft {R : Type*} [Semiring R] (P : R[X]) (a : R) : R :=
  P.sum fun e c ↦ a ^ e * c

/-- Unapplied unfolding equation for `PaperLib.Polynomial.evalLeft`. -/
theorem evalLeft_def {R : Type*} [Semiring R] :
    (evalLeft : R[X] → R → R) = fun P a ↦ P.sum fun e c ↦ a ^ e * c :=
  rfl

/-- `PaperLib.Polynomial.evalLeft P a` agrees with `MulOpposite.unop` of `Polynomial.eval` of
the opposite polynomial at `MulOpposite.op a`. -/
theorem evalLeft_eq_unop_eval_op {R : Type*} [Semiring R] (P : R[X]) (a : R) :
    evalLeft P a = unop ((opRingEquiv R (op P)).eval (op a)) := by
  rw [evalLeft, eval_eq_sum, sum_def, sum_def, support_opRingEquiv, unop_op,
    Finset.unop_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coeff_opRingEquiv, unop_op, ← op_pow, ← op_mul, unop_op]

/-- Left evaluation of `0 : R[X]` at `a` equals `0`. -/
@[simp, grind =]
theorem evalLeft_zero {R : Type*} [Semiring R] (a : R) : evalLeft (0 : R[X]) a = 0 := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation of `1 : R[X]` at `a` equals `1`. -/
@[simp, grind =]
theorem evalLeft_one {R : Type*} [Semiring R] (a : R) : evalLeft (1 : R[X]) a = 1 := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation of a constant polynomial `C c` at `a` equals `c`. -/
@[simp, grind =]
theorem evalLeft_C {R : Type*} [Semiring R] (c a : R) : evalLeft (C c) a = c := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation of `X` at `a` equals `a`. -/
@[simp, grind =]
theorem evalLeft_X {R : Type*} [Semiring R] (a : R) : evalLeft (X : R[X]) a = a := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation of `X ^ n` at `a` equals `a ^ n`. -/
@[simp, grind =]
theorem evalLeft_X_pow {R : Type*} [Semiring R] (n : ℕ) (a : R) :
    evalLeft (X ^ n : R[X]) a = a ^ n := by
  simp [evalLeft_eq_unop_eval_op, eval_X_pow]

/-- Left evaluation of `monomial n c` at `a` equals `a ^ n * c`. -/
@[simp, grind =]
theorem evalLeft_monomial {R : Type*} [Semiring R] (n : ℕ) (c a : R) :
    evalLeft (monomial n c) a = a ^ n * c := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation commutes with right multiplication by a constant polynomial `C c`. -/
@[simp, grind =]
theorem evalLeft_mul_C {R : Type*} [Semiring R] (P : R[X]) (c a : R) :
    evalLeft (P * C c) a = evalLeft P a * c := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation of `X * P` at `a` equals `a * evalLeft P a`. -/
@[simp, grind =]
theorem evalLeft_X_mul {R : Type*} [Semiring R] (P : R[X]) (a : R) :
    evalLeft (X * P) a = a * evalLeft P a := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation is additive in the polynomial argument. -/
@[simp, grind =]
theorem evalLeft_add {R : Type*} [Semiring R] (P Q : R[X]) (a : R) :
    evalLeft (P + Q) a = evalLeft P a + evalLeft Q a := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation commutes with negation in the polynomial argument. -/
@[simp, grind =]
theorem evalLeft_neg {R : Type*} [Ring R] (P : R[X]) (a : R) :
    evalLeft (-P) a = -evalLeft P a := by
  simp [evalLeft_eq_unop_eval_op]

/-- Left evaluation commutes with subtraction in the polynomial argument. -/
@[simp, grind =]
theorem evalLeft_sub {R : Type*} [Ring R] (P Q : R[X]) (a : R) :
    evalLeft (P - Q) a = evalLeft P a - evalLeft Q a := by
  simp [evalLeft_eq_unop_eval_op]

/-- Over any ring `R`, left evaluation of `(X - C a) * P` at `a` vanishes. -/
@[simp, grind =]
theorem evalLeft_X_sub_C_mul {R : Type*} [Ring R] (P : R[X]) (a : R) :
    evalLeft ((X - C a) * P) a = 0 := by
  rw [evalLeft_eq_unop_eval_op]
  simp [eval_mul_X_sub_C]

/-- Over a commutative semiring `R`, `PaperLib.Polynomial.evalLeft` coincides with
`Polynomial.eval`. -/
theorem evalLeft_eq_eval {R : Type*} [CommSemiring R] (P : R[X]) (a : R) :
    evalLeft P a = P.eval a := by
  rw [evalLeft, eval_eq_sum]
  exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _

/-- Left evaluation of a mapped polynomial `M.map (algebraMap S R)` at `algebraMap S R s` equals
`algebraMap S R (M.eval s)`. -/
@[simp, grind =]
theorem evalLeft_map_algebraMap {S R : Type*} [CommSemiring S] [Semiring R] [Algebra S R]
    (M : S[X]) (s : S) :
    evalLeft (M.map (algebraMap S R)) (algebraMap S R s) = algebraMap S R (M.eval s) := by
  induction M using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [Algebra.commutes]

/-- Left evaluation commutes with arbitrary ring homomorphisms. -/
theorem evalLeft_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (P : R[X]) (a : R) :
    evalLeft (P.map f) (f a) = f (evalLeft P a) := by
  induction P using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

/-- **Noncommutative Left Factor Theorem**: over any ring `R`, `X - C a` is a left factor of
`P : R[X]` if and only if `evalLeft P a = 0`. -/
theorem exists_X_sub_C_mul_iff_evalLeft_eq_zero {R : Type*} [Ring R] (P : R[X]) (a : R) :
    (∃ Q : R[X], P = (X - C a) * Q) ↔ evalLeft P a = 0 := by
  have heqv : (∃ Q : R[X], P = (X - C a) * Q) ↔
      ∃ Q' : Rᵐᵒᵖ[X], opRingEquiv R (op P) = Q' * (X - C (op a)) := by
    constructor
    · rintro ⟨Q, rfl⟩; exact ⟨opRingEquiv R (op Q), by simp⟩
    · rintro ⟨Q', hQ'⟩
      refine ⟨unop ((opRingEquiv R).symm Q'), ?_⟩
      apply op_injective; apply (opRingEquiv R).injective; simpa using hQ'
  rw [heqv, exists_mul_X_sub_C_iff_eval_eq_zero, evalLeft_eq_unop_eval_op]
  exact ⟨fun h ↦ by rw [h, unop_zero], fun h ↦ unop_injective (by simpa using h)⟩

end LeftEval

section ConjPoly

/-- Coefficientwise `star` involution on polynomials over a `StarRing`, sending
`∑ c_k X ^ k` to `∑ (star c_k) X ^ k`. -/
@[expose]
noncomputable def starCoeff {S : Type*} [Semiring S] [StarRing S] (P : S[X]) : S[X] :=
  ∑ k ∈ P.support, monomial k (star (P.coeff k))

/-- Unapplied unfolding equation for `PaperLib.Polynomial.starCoeff`. -/
theorem starCoeff_def {S : Type*} [Semiring S] [StarRing S] :
    (starCoeff : S[X] → S[X]) = fun P ↦ ∑ k ∈ P.support, monomial k (star (P.coeff k)) :=
  rfl

/-- The `k`-th coefficient of `PaperLib.Polynomial.starCoeff P` is `star (P.coeff k)`. -/
@[simp, grind =]
theorem coeff_starCoeff {S : Type*} [Semiring S] [StarRing S] (P : S[X]) (k : ℕ) :
    (starCoeff P).coeff k = star (P.coeff k) := by
  rw [starCoeff, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hk : k ∈ P.support
  · simp [hk]
  · simp [hk, notMem_support_iff.mp hk]

/-- `PaperLib.Polynomial.starCoeff` preserves polynomial support. -/
@[simp, grind =]
theorem support_starCoeff {S : Type*} [Semiring S] [StarRing S] (P : S[X]) :
    (starCoeff P).support = P.support := by
  ext k; simp [mem_support_iff]

/-- `PaperLib.Polynomial.starCoeff` preserves `natDegree`. -/
@[simp, grind =]
theorem natDegree_starCoeff {S : Type*} [Semiring S] [StarRing S] (P : S[X]) :
    (starCoeff P).natDegree = P.natDegree := by
  by_cases h0 : P = 0
  · subst h0
    have h0' : starCoeff (0 : S[X]) = 0 := by ext k; simp
    simp [h0']
  · have hc0 : starCoeff P ≠ 0 := fun hc ↦
      h0 (by ext k; exact star_injective (by simpa using congrArg (fun Q : S[X] ↦ Q.coeff k) hc))
    rw [natDegree_eq_support_max' h0, natDegree_eq_support_max' hc0]
    simp

/-- `PaperLib.Polynomial.starCoeff` is an involution. -/
@[simp, grind =]
theorem starCoeff_starCoeff {S : Type*} [Semiring S] [StarRing S] (P : S[X]) :
    starCoeff (starCoeff P) = P := by
  ext k; simp

@[simp, grind =]
theorem starCoeff_zero {S : Type*} [Semiring S] [StarRing S] : starCoeff (0 : S[X]) = 0 := by
  ext k; simp

@[simp, grind =]
theorem starCoeff_one {S : Type*} [Semiring S] [StarRing S] : starCoeff (1 : S[X]) = 1 := by
  ext k; simp only [coeff_starCoeff, coeff_one]; split_ifs <;> simp

@[simp, grind =]
theorem starCoeff_C {S : Type*} [Semiring S] [StarRing S] (c : S) :
    starCoeff (C c) = C (star c) := by
  ext k; simp only [coeff_starCoeff, coeff_C]; split_ifs <;> simp

@[simp, grind =]
theorem starCoeff_X {S : Type*} [Semiring S] [StarRing S] : starCoeff (X : S[X]) = X := by
  ext k; simp only [coeff_starCoeff, coeff_X]; split_ifs <;> simp

@[simp, grind =]
theorem starCoeff_add {S : Type*} [Semiring S] [StarRing S] (P Q : S[X]) :
    starCoeff (P + Q) = starCoeff P + starCoeff Q := by
  ext k; simp

@[simp, grind =]
theorem starCoeff_neg {S : Type*} [Ring S] [StarRing S] (P : S[X]) :
    starCoeff (-P) = -starCoeff P := by
  ext k; simp

@[simp, grind =]
theorem starCoeff_sub {S : Type*} [Ring S] [StarRing S] (P Q : S[X]) :
    starCoeff (P - Q) = starCoeff P - starCoeff Q := by
  ext k; simp

/-- `PaperLib.Polynomial.starCoeff` reverses multiplication:
`starCoeff (P * Q) = starCoeff Q * starCoeff P`. -/
@[simp, grind =]
theorem starCoeff_mul {S : Type*} [Semiring S] [StarRing S] (P Q : S[X]) :
    starCoeff (P * Q) = starCoeff Q * starCoeff P := by
  ext k
  rw [coeff_starCoeff, coeff_mul, star_sum, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap
    (f := fun ab ↦ (starCoeff Q).coeff ab.1 * (starCoeff P).coeff ab.2)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp [star_mul]

/-- Left evaluation of `starCoeff P` at `star r` equals `star (P.eval r)`. -/
@[simp, grind =]
theorem evalLeft_starCoeff_star {S : Type*} [Semiring S] [StarRing S] (P : S[X]) (r : S) :
    evalLeft (starCoeff P) (star r) = star (P.eval r) := by
  rw [evalLeft, eval_eq_sum, sum_def, sum_def, support_starCoeff, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_starCoeff, ← star_pow, ← star_mul]

/-- Any polynomial mapped from `R` into `ℍ[R, a, b, c]` is fixed by
`PaperLib.Polynomial.starCoeff`. -/
@[simp, grind =]
theorem starCoeff_map_quaternionAlgebra {R : Type*} [CommRing R] (a b c : R) (M : R[X]) :
    starCoeff (M.map (algebraMap R ℍ[R, a, b, c])) = M.map (algebraMap R ℍ[R, a, b, c]) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_starCoeff, coeff_map]
  ext <;> simp [QuaternionAlgebra.algebraMap_eq]

end ConjPoly

end PaperLib.Polynomial

/-! ### 2. One-sided and central algebraic closedness predicates -/

namespace PaperLib.DivisionRing

open MulOpposite _root_.Polynomial PaperLib.Polynomial

/-- A division ring `D` is right algebraically closed if every polynomial of positive degree in
`D[X]` has a right root in `D`. -/
@[expose]
def IsRightAlgClosed (D : Type*) [DivisionRing D] : Prop :=
  ∀ p : _root_.Polynomial D, 0 < p.natDegree → ∃ r : D, p.eval r = 0

/-- Unapplied unfolding equation for `PaperLib.DivisionRing.IsRightAlgClosed`. -/
theorem isRightAlgClosed_def (D : Type*) [DivisionRing D] :
    IsRightAlgClosed D =
      (∀ p : _root_.Polynomial D, 0 < p.natDegree → ∃ r : D, p.eval r = 0) :=
  rfl

/-- Logical characterization of `PaperLib.DivisionRing.IsRightAlgClosed`. -/
theorem isRightAlgClosed_iff {D : Type*} [DivisionRing D] :
    IsRightAlgClosed D ↔
      ∀ p : _root_.Polynomial D, 0 < p.natDegree → ∃ r : D, p.eval r = 0 :=
  Iff.rfl

/-- Every algebraically closed field is right algebraically closed. -/
theorem IsRightAlgClosed.of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] :
    IsRightAlgClosed K := by
  intro p hp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hp).ne'
  exact ⟨r, hr⟩

/-- A division ring `D` is left algebraically closed if every polynomial of positive degree in
`D[X]` has a left root in `D`. -/
@[expose]
def IsLeftAlgClosed (D : Type*) [DivisionRing D] : Prop :=
  ∀ p : _root_.Polynomial D, 0 < p.natDegree → ∃ r : D, evalLeft p r = 0

/-- Unapplied unfolding equation for `PaperLib.DivisionRing.IsLeftAlgClosed`. -/
theorem isLeftAlgClosed_def (D : Type*) [DivisionRing D] :
    IsLeftAlgClosed D =
      (∀ p : _root_.Polynomial D, 0 < p.natDegree → ∃ r : D, evalLeft p r = 0) :=
  rfl

/-- Logical characterization of `PaperLib.DivisionRing.IsLeftAlgClosed`. -/
theorem isLeftAlgClosed_iff {D : Type*} [DivisionRing D] :
    IsLeftAlgClosed D ↔
      ∀ p : _root_.Polynomial D, 0 < p.natDegree → ∃ r : D, evalLeft p r = 0 :=
  Iff.rfl

/-- `D` is left algebraically closed if and only if `Dᵐᵒᵖ` is right algebraically closed. -/
theorem isLeftAlgClosed_iff_isRightAlgClosed_mulOpposite {D : Type*} [DivisionRing D] :
    IsLeftAlgClosed D ↔ IsRightAlgClosed Dᵐᵒᵖ := by
  constructor
  · intro h p hp
    let q : D[X] := unop ((opRingEquiv D).symm p)
    have hq_deg : 0 < q.natDegree := by
      have hp_eq : opRingEquiv D (op q) = p := by simp [q]
      rwa [← hp_eq, natDegree_opRingEquiv, unop_op] at hp
    obtain ⟨r, hr⟩ := h q hq_deg
    refine ⟨op r, ?_⟩
    have heval : evalLeft q r = unop (p.eval (op r)) := by
      have hp_eq : opRingEquiv D (op q) = p := by simp [q]
      rw [evalLeft_eq_unop_eval_op, hp_eq]
    rw [hr] at heval
    exact unop_injective (by simpa using heval.symm)
  · intro h p hp
    have hp_deg : 0 < (opRingEquiv D (op p)).natDegree := by simpa using hp
    obtain ⟨r, hr⟩ := h (opRingEquiv D (op p)) hp_deg
    refine ⟨unop r, ?_⟩
    rw [evalLeft_eq_unop_eval_op, op_unop, hr, unop_zero]

/-- Every algebraically closed field is left algebraically closed. -/
theorem IsLeftAlgClosed.of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] :
    IsLeftAlgClosed K := by
  intro p hp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hp).ne'
  exact ⟨r, by simpa [evalLeft_eq_eval] using hr⟩

/-- A division ring `D` is centrally algebraically closed if the centralizer division ring
`Subfield.centralizer (Set.range a)` of every finite pairwise commuting tuple `a : Fin n → D` is
right algebraically closed. -/
@[expose]
def IsCentrallyAlgClosed (D : Type*) [DivisionRing D] : Prop :=
  ∀ (n : ℕ) (a : Fin n → D), (∀ i j, Commute (a i) (a j)) →
    IsRightAlgClosed (Subfield.centralizer (Set.range a))

/-- Unapplied unfolding equation for `PaperLib.DivisionRing.IsCentrallyAlgClosed`. -/
theorem isCentrallyAlgClosed_def (D : Type*) [DivisionRing D] :
    IsCentrallyAlgClosed D =
      (∀ (n : ℕ) (a : Fin n → D), (∀ i j, Commute (a i) (a j)) →
        IsRightAlgClosed (Subfield.centralizer (Set.range a))) :=
  rfl

/-- Logical characterization of `PaperLib.DivisionRing.IsCentrallyAlgClosed`. -/
theorem isCentrallyAlgClosed_iff {D : Type*} [DivisionRing D] :
    IsCentrallyAlgClosed D ↔
      ∀ (n : ℕ) (a : Fin n → D), (∀ i j, Commute (a i) (a j)) →
        IsRightAlgClosed (Subfield.centralizer (Set.range a)) :=
  Iff.rfl

end PaperLib.DivisionRing

namespace PaperLib.RingEquiv

open PaperLib.DivisionRing _root_.Polynomial PaperLib.Polynomial

private lemma isRightAlgClosed_of_ringEquiv {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    (e : D₁ ≃+* D₂) (h : IsRightAlgClosed D₁) : IsRightAlgClosed D₂ := by
  intro p hp
  have hp1 : 0 < (p.map e.symm.toRingHom).natDegree := by
    rwa [natDegree_map_eq_of_injective e.symm.injective]
  obtain ⟨r, hr⟩ := h (p.map e.symm.toRingHom) hp1
  refine ⟨e r, ?_⟩
  have hev : (p.map e.symm.toRingHom).eval (e.symm (e r)) = e.symm (p.eval (e r)) :=
    eval_map_apply e.symm.toRingHom (e r)
  rw [e.symm_apply_apply, hr] at hev
  exact e.symm.injective (by rw [← hev, map_zero])

/-- Right algebraic closedness transports across ring isomorphisms of division rings. -/
theorem isRightAlgClosed_iff {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    (e : D₁ ≃+* D₂) : IsRightAlgClosed D₁ ↔ IsRightAlgClosed D₂ :=
  ⟨isRightAlgClosed_of_ringEquiv e, isRightAlgClosed_of_ringEquiv e.symm⟩

private lemma isLeftAlgClosed_of_ringEquiv {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    (e : D₁ ≃+* D₂) (h : IsLeftAlgClosed D₁) : IsLeftAlgClosed D₂ := by
  intro p hp
  have hp1 : 0 < (p.map e.symm.toRingHom).natDegree := by
    rwa [natDegree_map_eq_of_injective e.symm.injective]
  obtain ⟨r, hr⟩ := h (p.map e.symm.toRingHom) hp1
  refine ⟨e r, ?_⟩
  have hev := evalLeft_map e.symm.toRingHom p (e r)
  change evalLeft (p.map e.symm.toRingHom) (e.symm (e r)) = e.symm (evalLeft p (e r)) at hev
  rw [e.symm_apply_apply, hr] at hev
  exact e.symm.injective (by rw [← hev, map_zero])

/-- Left algebraic closedness transports across ring isomorphisms of division rings. -/
theorem isLeftAlgClosed_iff {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    (e : D₁ ≃+* D₂) : IsLeftAlgClosed D₁ ↔ IsLeftAlgClosed D₂ :=
  ⟨isLeftAlgClosed_of_ringEquiv e, isLeftAlgClosed_of_ringEquiv e.symm⟩

private def centralizerCongr {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    (e : D₁ ≃+* D₂) (S : Set D₁) :
    Subfield.centralizer S ≃+* Subfield.centralizer (e '' S) where
  toFun x := ⟨e x.1, Subfield.mem_centralizer_iff.mpr fun _ ⟨g, hg, hge⟩ ↦ by
    subst hge
    rw [← map_mul, ← map_mul, Subfield.mem_centralizer_iff.mp x.2 g hg]⟩
  invFun y := ⟨e.symm y.1, Subfield.mem_centralizer_iff.mpr fun g hg ↦ by
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Subfield.mem_centralizer_iff.mp y.2 (e g) (Set.mem_image_of_mem e hg)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

private lemma isCentrallyAlgClosed_of_ringEquiv {D₁ D₂ : Type*} [DivisionRing D₁]
    [DivisionRing D₂] (e : D₁ ≃+* D₂) (h : IsCentrallyAlgClosed D₁) :
    IsCentrallyAlgClosed D₂ := by
  intro n a ha
  let b : Fin n → D₁ := fun i ↦ e.symm (a i)
  have hb : ∀ i j, Commute (b i) (b j) := fun i j ↦ by
    apply e.injective
    simpa [b, Commute, SemiconjBy] using (ha i j).eq
  have him : e '' Set.range b = Set.range a := by
    ext y; simp [b]
  have hiso : Subfield.centralizer (Set.range b) ≃+* Subfield.centralizer (Set.range a) :=
    (centralizerCongr e (Set.range b)).trans (_root_.RingEquiv.subfieldCongr (by rw [him]))
  exact (PaperLib.RingEquiv.isRightAlgClosed_iff hiso).mp (h n b hb)

/-- Central algebraic closedness transports across ring isomorphisms of division rings. -/
theorem isCentrallyAlgClosed_iff {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    (e : D₁ ≃+* D₂) : IsCentrallyAlgClosed D₁ ↔ IsCentrallyAlgClosed D₂ :=
  ⟨isCentrallyAlgClosed_of_ringEquiv e, isCentrallyAlgClosed_of_ringEquiv e.symm⟩

end PaperLib.RingEquiv

namespace PaperLib.DivisionRing

/-- Every centrally algebraically closed division ring is right algebraically closed. -/
theorem IsCentrallyAlgClosed.isRightAlgClosed {D : Type*} [DivisionRing D]
    (hD : IsCentrallyAlgClosed D) : IsRightAlgClosed D := by
  have h0 : IsRightAlgClosed (Subfield.centralizer (Set.range (Fin.elim0 : Fin 0 → D))) :=
    hD 0 Fin.elim0 fun i ↦ Fin.elim0 i
  have htop : Subfield.centralizer (Set.range (Fin.elim0 : Fin 0 → D)) = ⊤ := by
    rw [Set.range_eq_empty, Subfield.centralizer_empty]
  exact (PaperLib.RingEquiv.isRightAlgClosed_iff
    ((_root_.RingEquiv.subfieldCongr htop).trans Subfield.topEquiv)).mp h0

/-- The centralizer of any finite pairwise commuting tuple in a centrally algebraically closed
division ring is itself centrally algebraically closed. -/
theorem IsCentrallyAlgClosed.centralizer {D : Type*} [DivisionRing D]
    (hD : IsCentrallyAlgClosed D) {n : ℕ} (a : Fin n → D) (ha : ∀ i j, Commute (a i) (a j)) :
    IsCentrallyAlgClosed (Subfield.centralizer (Set.range a)) := by
  intro m b hb
  let E := Subfield.centralizer (Set.range a)
  let c : Fin (n + m) → D := Fin.append a (fun j ↦ (b j : D))
  have hc : ∀ i j, Commute (c i) (c j) := by
    intro i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simpa [c] using ha i₁ j₁
    · simpa [c, Commute, SemiconjBy] using
        (Subfield.mem_centralizer_iff.mp (b j₂).2 (a i₁) ⟨i₁, rfl⟩)
    · simpa [c, Commute, SemiconjBy] using
        ((Subfield.mem_centralizer_iff.mp (b i₂).2 (a j₁) ⟨j₁, rfl⟩)).symm
    · simpa [c, Commute, SemiconjBy] using congrArg Subtype.val (hb i₂ j₂).eq
  have hiso : Subfield.centralizer (Set.range b) ≃+* Subfield.centralizer (Set.range c) :=
    { toFun := fun x ↦ ⟨x.1.1, Subfield.mem_centralizer_iff.mpr fun g hg ↦ by
        obtain ⟨k, rfl⟩ := hg
        refine Fin.addCases (fun i₁ ↦ ?_) (fun j₂ ↦ ?_) k
        · simpa [c] using Subfield.mem_centralizer_iff.mp x.1.2 (a i₁) ⟨i₁, rfl⟩
        · simpa [c] using congrArg Subtype.val
            (Subfield.mem_centralizer_iff.mp x.2 (b j₂) ⟨j₂, rfl⟩)⟩
      invFun := fun y ↦
        have hyE : y.1 ∈ E := Subfield.mem_centralizer_iff.mpr fun g hg ↦ by
          obtain ⟨i₁, rfl⟩ := hg
          simpa [c] using
            Subfield.mem_centralizer_iff.mp y.2 (c (Fin.castAdd m i₁)) ⟨Fin.castAdd m i₁, rfl⟩
        ⟨⟨y.1, hyE⟩, Subfield.mem_centralizer_iff.mpr fun g hg ↦ by
          obtain ⟨j₂, rfl⟩ := hg
          exact Subtype.ext (by
            simpa [c] using
              Subfield.mem_centralizer_iff.mp y.2 (c (Fin.natAdd n j₂)) ⟨Fin.natAdd n j₂, rfl⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (PaperLib.RingEquiv.isRightAlgClosed_iff hiso).mpr (hD (n + m) c hc)

/-- Every algebraically closed field is centrally algebraically closed. -/
theorem IsCentrallyAlgClosed.of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] :
    IsCentrallyAlgClosed K := by
  intro n a _
  have htop : Subfield.centralizer (Set.range a) = ⊤ :=
    Subfield.ext fun x ↦ by simp [Subfield.mem_centralizer_iff, mul_comm]
  exact (PaperLib.RingEquiv.isRightAlgClosed_iff
    ((_root_.RingEquiv.subfieldCongr htop).trans Subfield.topEquiv)).mpr
    IsRightAlgClosed.of_isAlgClosed

end PaperLib.DivisionRing

/-! ### 3. Niven–Jacobson theorem and quaternion centralizers over real closed fields -/

namespace PaperLib.Quaternion

open _root_.Quaternion

section RealClosedDivisionRing

/-- Over any real closed field `F`, the quaternion norm form vanishes only at `0`. -/
@[scoped simp, scoped grind =]
theorem normForm_eq_zero_iff {F : Type*} [Field F] [IsRealClosed F] (x : ℍ[F]) :
    QuaternionAlgebra.normForm (-1) 0 (-1) x = 0 ↔ x = 0 := by
  let : LinearOrder F := IsRealClosed.linearOrder F
  have : IsStrictOrderedRing F := IsRealClosed.isStrictOrderedRing F
  rw [← normSq_eq_normForm]
  exact normSq_eq_zero

/-- Over any real closed field `F`, every nonzero quaternion in `ℍ[F]` is a unit. -/
theorem isUnit_of_ne_zero_of_isRealClosed {F : Type*} [Field F] [IsRealClosed F] {x : ℍ[F]}
    (hx : x ≠ 0) : IsUnit x := by
  rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, isUnit_iff_ne_zero]
  exact mt (normForm_eq_zero_iff x).mp hx

/-- Canonical `DivisionRing` structure on `ℍ[F]` over an arbitrary real closed field `F`,
constructed via the intrinsic order `IsRealClosed.linearOrder F`. Declared as a `def` rather
than a global `instance` to avoid diamonds with `Quaternion.instDivisionRing` on ordered fields
such as `ℝ`. -/
@[expose, instance_reducible]
noncomputable def divisionRingOfIsRealClosed (F : Type*) [Field F] [IsRealClosed F] :
    DivisionRing ℍ[F] :=
  let : LinearOrder F := IsRealClosed.linearOrder F
  let : IsStrictOrderedRing F := IsRealClosed.isStrictOrderedRing F
  _root_.Quaternion.instDivisionRing

end RealClosedDivisionRing

section NivenJacobson

open _root_.Polynomial PaperLib.Polynomial

private lemma eq_of_C_mul_sub_eq_sub_mul_monic {R : Type*} [Ring R] [NoZeroDivisors R]
    {c : R} (hc : c ≠ 0) {Q M T : R[X]} (hM : M.Monic) (hQM : Q.Monic)
    (hdeg : Q.degree = M.degree) (h : C c * (Q - M) = (T - C c) * M) : Q = M := by
  have : Nontrivial R := ⟨⟨c, 0, hc⟩⟩
  have hdeg_diff : (C c * (Q - M)).degree < M.degree := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    have hqm : (Q - M).degree < M.degree :=
      degree_sub_lt_right hdeg hM.ne_zero (hQM.leadingCoeff.trans hM.leadingCoeff.symm)
    calc (C c).degree + (Q - M).degree ≤ 0 + (Q - M).degree := by gcongr; exact degree_C_le
      _ = (Q - M).degree := zero_add _
      _ < M.degree := hqm
  have hT0 : T - C c = 0 := Monic.eq_zero_of_mul_left_degree_lt hM (h ▸ hdeg_diff)
  rw [hT0, zero_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr hc))

private lemma exists_root_real_quadratic_quaternion {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] {M : F[X]} (hM_mon : M.Monic)
    (hM_irr : Irreducible M) (hM_deg : M.natDegree = 2) :
    ∃ z : ℍ[F], (M.map (algebraMap F ℍ[F])).eval z = 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hM_eq : M = X ^ 2 + C (M.coeff 1) * X + C (M.coeff 0) := by
    have h := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hM_deg.le)
    have hlc : M.coeff 2 = 1 := by simpa [Monic.def, leadingCoeff, hM_deg] using hM_mon
    simpa [hlc] using h
  have hdisc := (irreducible_iff_natDegree_or_discrim_neg.mp hM_irr).resolve_left (by omega)
  have hnonneg : 0 ≤ M.coeff 0 - (M.coeff 1 / 2) ^ 2 := by
    have hd := hdisc.2
    have hc2 : M.coeff 2 = 1 := by simpa [Monic.def, leadingCoeff, hM_deg] using hM_mon
    rw [hc2, discrim] at hd
    linarith
  obtain ⟨v, hv⟩ := IsSquare.of_nonneg hnonneg
  have hv4 : 4 * M.coeff 0 - M.coeff 1 ^ 2 = 4 * (v * v) := by
    field_simp at hv
    linear_combination hv
  let z : ℍ[F] := ⟨-(M.coeff 1 / 2), v, 0, 0⟩
  refine ⟨z, ?_⟩
  rw [hM_eq, _root_.Polynomial.map_add, _root_.Polynomial.map_add, _root_.Polynomial.map_pow,
    _root_.Polynomial.map_mul, _root_.Polynomial.map_C, _root_.Polynomial.map_C,
    _root_.Polynomial.map_X]
  simp only [eval_add, eval_X_pow, eval_C_mul, eval_X, eval_C]
  ext <;> simp [z, sq]
  · field_simp
    linear_combination hv4
  · field_simp
    ring

private lemma exists_normPoly_quaternion {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (P : ℍ[F][X]) :
    ∃ N : F[X], N.map (algebraMap F ℍ[F]) = starCoeff P * P ∧
      N.natDegree = 2 * P.natDegree := by
  let N_H : ℍ[F][X] := starCoeff P * P
  have hconj_N : starCoeff N_H = N_H := by simp [N_H]
  have hcoeff_re : ∀ k : ℕ, N_H.coeff k = ((N_H.coeff k).re : ℍ[F]) := fun k ↦ by
    rw [← star_eq_self]
    simpa only [coeff_starCoeff] using congrArg (fun Q : ℍ[F][X] ↦ Q.coeff k) hconj_N
  let N : F[X] := ∑ k ∈ Finset.range (N_H.natDegree + 1), monomial k (N_H.coeff k).re
  have hN_map : N.map (algebraMap F ℍ[F]) = N_H := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [coeff_map, _root_.Quaternion.algebraMap_def]
    by_cases hk : k ≤ N_H.natDegree
    · simp only [N, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_range, Nat.lt_succ_iff.mpr hk, ite_true]
      exact (hcoeff_re k).symm
    · have hLHS : N.coeff k = 0 := by
        simp only [N, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
          Finset.mem_range, ite_eq_right_iff]
        intro hk'; omega
      rw [hLHS, coe_zero, coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hk)]
  refine ⟨N, hN_map, ?_⟩
  by_cases hP0 : P = 0
  · have hN0 : N = 0 := map_injective (algebraMap F ℍ[F]) algebraMap_injective
      (by simpa [N_H, hP0] using hN_map)
    simp [hP0, hN0]
  · have hc_ne : N_H.coeff (2 * P.natDegree) ≠ 0 := by
      have hc : N_H.coeff (2 * P.natDegree) = star P.leadingCoeff * P.leadingCoeff := by
        rw [two_mul, coeff_mul_add_eq_of_natDegree_le (natDegree_starCoeff P).le le_rfl,
          coeff_starCoeff, leadingCoeff]
      rw [hc, _root_.Quaternion.star_mul_self]
      intro h0
      rw [← coe_zero, coe_inj, normSq_eq_zero] at h0
      exact leadingCoeff_ne_zero.mpr hP0 h0
    have hle : N_H.natDegree ≤ 2 * P.natDegree := by
      have := natDegree_mul_le (p := starCoeff P) (q := P)
      rwa [natDegree_starCoeff, ← two_mul] at this
    have hNH_deg : N_H.natDegree = 2 * P.natDegree :=
      le_antisymm hle (le_natDegree_of_ne_zero hc_ne)
    have := congrArg natDegree hN_map
    rwa [natDegree_map_eq_of_injective algebraMap_injective, hNH_deg] at this

private lemma nivenJacobson_quadratic_step {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] (P : ℍ[F][X]) {N M : F[X]}
    (hN_map : N.map (algebraMap F ℍ[F]) = starCoeff P * P)
    (hM_mon : M.Monic) (hM_irr : Irreducible M) (hM2 : M.natDegree = 2) (hM_dvd : M ∣ N) :
    ∃ r : ℍ[F], P.eval r = 0 := by
  let M_H : ℍ[F][X] := M.map (algebraMap F ℍ[F])
  have hMH_mon : M_H.Monic := hM_mon.map _
  have hMH_nat : M_H.natDegree = 2 := by
    rw [natDegree_map_eq_of_injective algebraMap_injective, hM2]
  have hMH_deg : M_H.degree = 2 := by rw [degree_eq_natDegree hMH_mon.ne_zero, hMH_nat]; rfl
  have hMH_ne1 : M_H ≠ 1 := fun h ↦ by
    have := congrArg natDegree h; rw [hMH_nat, natDegree_one] at this; omega
  have hMH_comm : ∀ A : ℍ[F][X], Commute A M_H := fun A ↦ commute_map_algebraMap A M
  let Q := divByMonicRight P M_H
  let R := modByMonicRight P M_H
  have hP_div : Q * M_H + R = P := divByMonicRight_mul_add_modByMonicRight P M_H
  have hR_lt : R.natDegree < 2 := by
    rw [← hMH_nat]; exact natDegree_modByMonicRight_lt P hMH_mon hMH_ne1
  obtain ⟨r₁, r₀, hR_eq⟩ : ∃ r₁ r₀ : ℍ[F], R = C r₁ * X + C r₀ := ⟨R.coeff 1, R.coeff 0,
    eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le (n := 1) (by omega))⟩
  obtain ⟨W₀, hW₀⟩ := hM_dvd
  have hW : starCoeff P * P = M_H * (W₀.map (algebraMap F ℍ[F])) := by
    rw [← hN_map, hW₀, _root_.Polynomial.map_mul]
  have hP_conj : starCoeff P = M_H * starCoeff Q + starCoeff R := by
    rw [← hP_div, starCoeff_add, starCoeff_mul, starCoeff_map_quaternionAlgebra]
  have hNH_eq : starCoeff P * P =
      M_H * (starCoeff Q * Q * M_H + starCoeff Q * R + starCoeff R * Q) + starCoeff R * R := by
    calc starCoeff P * P
        = (M_H * starCoeff Q + starCoeff R) * (Q * M_H + R) := by rw [hP_conj, hP_div]
      _ = M_H * (starCoeff Q * Q * M_H) + M_H * (starCoeff Q * R) +
            (starCoeff R * Q) * M_H + starCoeff R * R := by noncomm_ring
      _ = M_H * (starCoeff Q * Q * M_H) + M_H * (starCoeff Q * R) +
            M_H * (starCoeff R * Q) + starCoeff R * R := by rw [(hMH_comm (starCoeff R * Q)).eq]
      _ = M_H * (starCoeff Q * Q * M_H + starCoeff Q * R + starCoeff R * Q) +
            starCoeff R * R := by noncomm_ring
  let T := W₀.map (algebraMap F ℍ[F]) -
    (starCoeff Q * Q * M_H + starCoeff Q * R + starCoeff R * Q)
  have hT : starCoeff R * R = M_H * T := by dsimp [T]; rw [mul_sub, ← hW, hNH_eq]; abel
  by_cases hr₁ : r₁ = 0
  · have hR_c : R = C r₀ := by simp [hR_eq, hr₁]
    have hRR_c : starCoeff R * R = C (algebraMap F ℍ[F] (normSq r₀)) := by
      rw [hR_c, starCoeff_C, ← C_mul, _root_.Quaternion.star_mul_self]; rfl
    have hC_sub : C (algebraMap F ℍ[F] (normSq r₀)) - 0 = T * M_H := by
      rw [sub_zero, ← hRR_c, hT, (hMH_comm T).eq]
    have hT0 : T = 0 := Monic.eq_zero_of_sub_eq_mul_of_degree_lt hMH_mon
      (lt_of_le_of_lt degree_C_le (by rw [hMH_deg]; exact WithBot.coe_lt_coe.mpr (by decide)))
      (by rw [hMH_deg]; exact WithBot.bot_lt_coe 2) hC_sub
    rw [hT0, zero_mul, sub_zero, C_eq_zero] at hC_sub
    have hnsq0 : normSq r₀ = 0 := algebraMap_injective (hC_sub.trans (map_zero _).symm)
    have hR0 : R = 0 := by simp [hR_c, normSq_eq_zero.mp hnsq0]
    obtain ⟨z, hz⟩ := exists_root_real_quadratic_quaternion hM_mon hM_irr hM2
    exact ⟨z, by rw [← hP_div, hR0, add_zero, eval_mul_map_algebraMap, hz, mul_zero]⟩
  · let z : ℍ[F] := -r₁⁻¹ * r₀
    have hzR : R.eval z = 0 := by
      rw [hR_eq, eval_add, eval_C_mul, eval_X, eval_C]
      simp [z, ← mul_assoc, mul_inv_cancel₀ hr₁]
    have hR_fac : R = C r₁ * (X - C z) := by
      rw [hR_eq, mul_sub, ← C_mul]
      have hz_eq : r₁ * z = -r₀ := by simp [z, ← mul_assoc, mul_inv_cancel₀ hr₁]
      rw [hz_eq, C_neg, sub_neg_eq_add]
    let Q_z : ℍ[F][X] := (X - C (star z)) * (X - C z)
    have hQz_mon : Q_z.Monic := (monic_X_sub_C (star z)).mul (monic_X_sub_C z)
    have hQz_deg : Q_z.degree = 2 := by rw [degree_mul, degree_X_sub_C, degree_X_sub_C]; rfl
    have hRR_eq : starCoeff R * R = C (algebraMap F ℍ[F] (normSq r₁)) * Q_z := by
      have hRc : starCoeff R = (X - C (star z)) * C (star r₁) := by
        rw [hR_fac, starCoeff_mul, starCoeff_sub, starCoeff_X, starCoeff_C, starCoeff_C]
      calc starCoeff R * R
          = (X - C (star z)) * (C (star r₁) * C r₁) * (X - C z) := by
              rw [hRc, hR_fac]; simp only [mul_assoc]
        _ = (X - C (star z)) * C (algebraMap F ℍ[F] (normSq r₁)) * (X - C z) := by
              rw [← C_mul, _root_.Quaternion.star_mul_self]; rfl
        _ = C (algebraMap F ℍ[F] (normSq r₁)) * Q_z := by
              have hc := commute_map_algebraMap (X - C (star z)) (C (normSq r₁))
              rw [_root_.Polynomial.map_C] at hc
              rw [hc.eq, mul_assoc]
    have hmul_diff : C (algebraMap F ℍ[F] (normSq r₁)) * (Q_z - M_H) =
        (T - C (algebraMap F ℍ[F] (normSq r₁))) * M_H := by
      rw [mul_sub, ← hRR_eq, hT, sub_mul, (hMH_comm T).eq]
    have hC_ne : algebraMap F ℍ[F] (normSq r₁) ≠ 0 := by
      rw [ne_eq, ← map_zero (algebraMap F ℍ[F]), algebraMap_injective.eq_iff, normSq_eq_zero]
      exact hr₁
    have hQz_eq : Q_z = M_H := eq_of_C_mul_sub_eq_sub_mul_monic hC_ne hMH_mon hQz_mon
      (hQz_deg.trans hMH_deg.symm) hmul_diff
    refine ⟨z, ?_⟩
    have hzM : M_H.eval z = 0 := by rw [← hQz_eq]; exact eval_mul_X_sub_C z
    rw [← hP_div, eval_add, eval_mul_map_algebraMap, hzM, mul_zero, zero_add, hzR]

private lemma nivenJacobson_ordered {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] (P : ℍ[F][X]) (hP : 0 < P.natDegree) :
    ∃ r : ℍ[F], P.eval r = 0 := by
  obtain ⟨N, hN_map, hN_deg⟩ := exists_normPoly_quaternion P
  have hN_pos : 0 < N.natDegree := by rw [hN_deg]; omega
  obtain ⟨f, hf_irr, hf_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos N hN_pos) (ne_zero_of_natDegree_gt hN_pos)
  let M : F[X] := f * C f.leadingCoeff⁻¹
  have hM_mon : M.Monic := monic_mul_leadingCoeff_inv hf_irr.ne_zero
  have hM_irr : Irreducible M := irreducible_mul_leadingCoeff_inv.mpr hf_irr
  have hM_dvd : M ∣ N := dvd_trans ⟨C f.leadingCoeff, by
    dsimp [M]; rw [mul_assoc, ← C_mul,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf_irr.ne_zero), C_1, mul_one]⟩ hf_dvd
  rcases natDegree_eq_one_or_two_of_irreducible hM_irr with hM1 | hM2
  · obtain ⟨x₀, hx₀⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr hM1)
    obtain ⟨W₀, hW₀⟩ := hM_dvd
    have hNx₀ : N.eval x₀ = 0 := by rw [hW₀, eval_mul, hx₀, zero_mul]
    have hx : (N.map (algebraMap F ℍ[F])).eval (algebraMap F ℍ[F] x₀) = 0 := by
      rw [eval_map_apply, hNx₀, map_zero]
    rw [hN_map] at hx
    have hcomm : ∀ i, Commute (P.coeff i) (algebraMap F ℍ[F] x₀) := fun i ↦ by
      rw [_root_.Quaternion.algebraMap_def]; exact (coe_commute x₀ _).symm
    rw [eval_mul_of_commute (starCoeff P) P (algebraMap F ℍ[F] x₀) hcomm] at hx
    have hstar : (starCoeff P).eval (algebraMap F ℍ[F] x₀) =
        star (P.eval (algebraMap F ℍ[F] x₀)) := by
      have h1 := evalLeft_starCoeff_star P (algebraMap F ℍ[F] x₀)
      have hsc : star (algebraMap F ℍ[F] x₀) = algebraMap F ℍ[F] x₀ := by
        rw [_root_.Quaternion.algebraMap_def, star_coe]
      rw [hsc] at h1
      have h2 : evalLeft (starCoeff P) (algebraMap F ℍ[F] x₀) =
          (starCoeff P).eval (algebraMap F ℍ[F] x₀) := by
        rw [evalLeft, eval_eq_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [_root_.Quaternion.algebraMap_def]
        exact (coe_commute x₀ _).pow_left e
      rw [← h2, h1]
    rw [hstar, _root_.Quaternion.star_mul_self, ← coe_zero, coe_inj, normSq_eq_zero] at hx
    exact ⟨algebraMap F ℍ[F] x₀, hx⟩
  · exact nivenJacobson_quadratic_step P hN_map hM_mon hM_irr hM2 hM_dvd

/-- **Niven–Jacobson Theorem**: over an ordered real closed field `F`, `ℍ[F]` is right
algebraically closed. -/
theorem isRightAlgClosed_of_isRealClosed (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] :
    PaperLib.DivisionRing.IsRightAlgClosed ℍ[F] :=
  fun P hP ↦ nivenJacobson_ordered P hP

/-- **Niven–Jacobson Theorem (order-free)**: over any real closed field `F`, `ℍ[F]` equipped with
`PaperLib.Quaternion.divisionRingOfIsRealClosed F` is right algebraically closed. -/
theorem isRightAlgClosed_divisionRingOfIsRealClosed (F : Type*) [Field F] [IsRealClosed F] :
    @PaperLib.DivisionRing.IsRightAlgClosed ℍ[F] (divisionRingOfIsRealClosed F) :=
  @isRightAlgClosed_of_isRealClosed F _ (IsRealClosed.linearOrder F)
    (IsRealClosed.isStrictOrderedRing F) _

/-- **Niven–Jacobson Theorem (left evaluation)**: over an ordered real closed field `F`, `ℍ[F]`
is left algebraically closed. -/
theorem isLeftAlgClosed_of_isRealClosed (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] :
    PaperLib.DivisionRing.IsLeftAlgClosed ℍ[F] := by
  intro P hP
  have hPc : 0 < (starCoeff P).natDegree := by simpa using hP
  obtain ⟨r, hr⟩ := nivenJacobson_ordered (starCoeff P) hPc
  refine ⟨star r, ?_⟩
  have hev := evalLeft_starCoeff_star (starCoeff P) r
  rw [starCoeff_starCoeff, hr, star_zero] at hev
  exact hev

/-- **Niven–Jacobson Theorem (left evaluation, order-free)**: over any real closed field `F`,
`ℍ[F]` equipped with `PaperLib.Quaternion.divisionRingOfIsRealClosed F` is left algebraically
closed. -/
theorem isLeftAlgClosed_divisionRingOfIsRealClosed (F : Type*) [Field F] [IsRealClosed F] :
    @PaperLib.DivisionRing.IsLeftAlgClosed ℍ[F] (divisionRingOfIsRealClosed F) :=
  @isLeftAlgClosed_of_isRealClosed F _ (IsRealClosed.linearOrder F)
    (IsRealClosed.isStrictOrderedRing F) _

end NivenJacobson

section CentralizerAlgClosed

open scoped IsMulCommutative

private lemma centralizer_singleton_facts_ordered {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {a : ℍ[F]} (ha : a ∉ Subalgebra.center F ℍ[F]) :
    Subalgebra.centralizer F ({a} : Set ℍ[F]) = Algebra.adjoin F ({a} : Set ℍ[F]) ∧
      IsField (Subalgebra.centralizer F ({a} : Set ℍ[F])) ∧
      Module.finrank F (Subalgebra.centralizer F ({a} : Set ℍ[F])) = 2 := by
  have : NeZero (2 : F) := ⟨two_ne_zero⟩
  have : Algebra.IsCentral F ℍ[F] := TauCeti.Quaternion.instIsCentral
  have : FiniteDimensional F ℍ[F] := Module.finite_of_finrank_pos (by rw [finrank_eq_four]; decide)
  let L : Subalgebra F ℍ[F] := Algebra.adjoin F ({a} : Set ℍ[F])
  have : IsDomain L := Subalgebra.isDomain L
  have hfield : IsField L := IsField.of_isDomain_of_finite F L
  have hL_deg : Module.finrank F L ≤ 2 := by
    let : Field L := hfield.toField
    have hle := TauCeti.Algebra.finrank_le_deg L.val
    have hdeg : TauCeti.Algebra.deg F ℍ[F] = 2 :=
      TauCeti.Algebra.deg_eq_of_finrank_eq_sq (by rw [finrank_eq_four]; norm_num)
    rwa [hdeg] at hle
  have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ by
    have ha_bot : a ∈ (⊥ : Subalgebra F ℍ[F]) := hbot ▸ Algebra.self_mem_adjoin_singleton F a
    exact ha ((Algebra.IsCentral.center_eq_bot F ℍ[F]).symm ▸ ha_bot)
  have hL_gt_one : 1 < Module.finrank F L := by
    by_contra! hle
    have hbot_fin : Module.finrank F (⊥ : Subalgebra F ℍ[F]) = 1 := by
      rw [(Algebra.botEquiv F ℍ[F]).toLinearEquiv.finrank_eq, Module.finrank_self]
    exact hL_ne_bot (Subalgebra.eq_of_le_of_finrank_le bot_le (by omega)).symm
  have hL_two : Module.finrank F L = 2 := by omega
  have hC_two : Module.finrank F (Subalgebra.centralizer F (L : Set ℍ[F])) = 2 := by
    have hmul := TauCeti.finrank_mul_finrank_centralizer_of_isField L hfield
    rw [hL_two, finrank_eq_four] at hmul
    omega
  have hcent_eq :
      Subalgebra.centralizer F (L : Set ℍ[F]) = Subalgebra.centralizer F ({a} : Set ℍ[F]) := by
    refine le_antisymm (Subalgebra.centralizer_le F {a} L Algebra.subset_adjoin) fun x hx ↦ ?_
    rw [Subalgebra.mem_centralizer_iff F]
    have hL_le : L ≤ Subalgebra.centralizer F {x} := Algebra.adjoin_le fun y hy ↦ by
      rcases hy with rfl
      exact (Subalgebra.mem_centralizer_iff F).mpr fun _ h ↦
        h ▸ ((Subalgebra.mem_centralizer_iff F).mp hx _ rfl).symm
    exact fun y hy ↦ ((Subalgebra.mem_centralizer_iff F).mp (hL_le hy) x rfl).symm
  have hL_le_cent : L ≤ Subalgebra.centralizer F ({a} : Set ℍ[F]) :=
    Algebra.adjoin_le fun y hy ↦ by
      rcases hy with rfl
      exact (Subalgebra.mem_centralizer_iff F).mpr fun _ h ↦ h ▸ rfl
  have hC_fin : Module.finrank F (Subalgebra.centralizer F ({a} : Set ℍ[F])) = 2 := by
    rwa [← hcent_eq]
  have heq : Subalgebra.centralizer F ({a} : Set ℍ[F]) = L :=
    (Subalgebra.eq_of_le_of_finrank_eq hL_le_cent (hL_two.trans hC_fin.symm)).symm
  refine ⟨heq, (Subalgebra.equivOfEq _ _ heq).toRingEquiv.toMulEquiv.isField hfield, hC_fin⟩

/-- For a non-central quaternion `a : ℍ[F]` over a real closed field `F`, its centralizer
`Subalgebra.centralizer F {a}` coincides with `Algebra.adjoin F {a}`. -/
theorem centralizer_singleton_eq_adjoin {F : Type*} [Field F] [IsRealClosed F] {a : ℍ[F]}
    (ha : a ∉ Subalgebra.center F ℍ[F]) :
    Subalgebra.centralizer F ({a} : Set ℍ[F]) = Algebra.adjoin F ({a} : Set ℍ[F]) :=
  (@centralizer_singleton_facts_ordered F _ (IsRealClosed.linearOrder F)
    (IsRealClosed.isStrictOrderedRing F) a ha).1

/-- For a non-central quaternion `a : ℍ[F]` over a real closed field `F`,
`Subalgebra.centralizer F {a}` is a field of degree `2` over `F`. -/
theorem isField_and_finrank_centralizer_singleton {F : Type*} [Field F] [IsRealClosed F]
    {a : ℍ[F]} (ha : a ∉ Subalgebra.center F ℍ[F]) :
    IsField (Subalgebra.centralizer F ({a} : Set ℍ[F])) ∧
      Module.finrank F (Subalgebra.centralizer F ({a} : Set ℍ[F])) = 2 :=
  (@centralizer_singleton_facts_ordered F _ (IsRealClosed.linearOrder F)
    (IsRealClosed.isStrictOrderedRing F) a ha).2

/-- For a non-central quaternion `a : ℍ[F]` over a real closed field `F`,
`Subalgebra.centralizer F {a}` is algebraically closed. -/
theorem isAlgClosed_centralizer_singleton {F : Type*} [Field F] [IsRealClosed F] {a : ℍ[F]}
    (ha : a ∉ Subalgebra.center F ℍ[F]) :
    @IsAlgClosed (Subalgebra.centralizer F ({a} : Set ℍ[F]))
      (isField_and_finrank_centralizer_singleton ha).1.toField := by
  let : Field (Subalgebra.centralizer F ({a} : Set ℍ[F])) :=
    (isField_and_finrank_centralizer_singleton ha).1.toField
  have : Algebra.IsQuadraticExtension F (Subalgebra.centralizer F ({a} : Set ℍ[F])) :=
    ⟨(isField_and_finrank_centralizer_singleton ha).2⟩
  exact TauCeti.RealClosure.isAlgClosed_of_isQuadraticExtension (R := F)

private lemma isRightAlgClosed_of_ringEquiv_isField {D C : Type*} [DivisionRing D] [Ring C]
    (hC : IsField C) (hAlg : @IsAlgClosed C hC.toField) (e : D ≃+* C) :
    PaperLib.DivisionRing.IsRightAlgClosed D := by
  let : Field C := hC.toField
  have : PaperLib.DivisionRing.IsRightAlgClosed C :=
    PaperLib.DivisionRing.IsRightAlgClosed.of_isAlgClosed
  exact (PaperLib.RingEquiv.isRightAlgClosed_iff e).mpr this

/-- Over an ordered real closed field `F`, `ℍ[F]` is centrally algebraically closed. -/
theorem isCentrallyAlgClosed_of_isRealClosed (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] :
    PaperLib.DivisionRing.IsCentrallyAlgClosed ℍ[F] := by
  intro n a ha
  by_cases hall : ∀ i, a i ∈ Subalgebra.center F ℍ[F]
  · have hmem : ∀ x : ℍ[F], x ∈ Subfield.centralizer (Set.range a) := fun x ↦
      Subfield.mem_centralizer_iff.mpr fun _ ⟨i, hi⟩ ↦
        hi ▸ (Subalgebra.mem_center_iff.mp (hall i) x).symm
    let e : Subfield.centralizer (Set.range a) ≃+* ℍ[F] :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, hmem x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact (PaperLib.RingEquiv.isRightAlgClosed_iff e).mpr (isRightAlgClosed_of_isRealClosed F)
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    let K := Subfield.centralizer (Set.range a)
    let C₀ := Subalgebra.centralizer F ({a i₀} : Set ℍ[F])
    have hKC_mem : ∀ x, x ∈ K ↔ x ∈ C₀ := by
      intro x
      constructor
      · intro hx
        exact (Subalgebra.mem_centralizer_iff F).mpr fun g hg ↦ by
          rcases hg with rfl
          exact Subfield.mem_centralizer_iff.mp hx (a i₀) ⟨i₀, rfl⟩
      · intro hx
        dsimp [C₀] at hx
        rw [centralizer_singleton_eq_adjoin hi₀] at hx
        have hadj : Algebra.adjoin F ({a i₀} : Set ℍ[F]) ≤
            Subalgebra.centralizer F (Set.range a) := Algebra.adjoin_le fun y hy ↦ by
          rcases hy with rfl
          exact (Subalgebra.mem_centralizer_iff F).mpr fun g ⟨j, hj⟩ ↦ by
            subst hj; exact (ha j i₀).eq
        exact hadj hx
    let hiso : K ≃+* C₀ :=
      { toFun := fun x ↦ ⟨x.1, (hKC_mem x.1).mp x.2⟩
        invFun := fun y ↦ ⟨y.1, (hKC_mem y.1).mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact isRightAlgClosed_of_ringEquiv_isField
      (isField_and_finrank_centralizer_singleton hi₀).1
      (isAlgClosed_centralizer_singleton hi₀) hiso

/-- Over any real closed field `F`, `ℍ[F]` equipped with
`PaperLib.Quaternion.divisionRingOfIsRealClosed F` is centrally algebraically closed. -/
theorem isCentrallyAlgClosed_divisionRingOfIsRealClosed (F : Type*) [Field F] [IsRealClosed F] :
    @PaperLib.DivisionRing.IsCentrallyAlgClosed ℍ[F] (divisionRingOfIsRealClosed F) :=
  @isCentrallyAlgClosed_of_isRealClosed F _ (IsRealClosed.linearOrder F)
    (IsRealClosed.isStrictOrderedRing F) _

end CentralizerAlgClosed

end PaperLib.Quaternion

/-! ### 4. Bounded irreducible degree, Frobenius over real closed fields, and Baer's theorem -/

namespace PaperLib.Field

open _root_.Polynomial

/-- A field whose irreducible polynomials have bounded degree is perfect. -/
theorem perfectField_of_bdd_irreducible_natDegree {F : Type*} [Field F] {N : ℕ}
    (hN : ∀ p : F[X], Irreducible p → p.natDegree ≤ N) : PerfectField F := by
  obtain ⟨p, _⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    have : ExpChar F p := inferInstance
    have hperf : PerfectRing F p := PerfectRing.ofSurjective F p fun a ↦ by
      by_contra! hno
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hno 0 (by simp [frobenius_def, zero_pow hp.ne_zero])
      let k : ℕ := N + 1
      have hpk_gt : N < p ^ k := (Nat.lt_succ_self N).trans (Nat.lt_pow_self hp.one_lt)
      let f : F[X] := X ^ (p ^ k) - C a
      have hf_mon : f.Monic := monic_X_pow_sub_C a (pow_ne_zero k hp.ne_zero)
      have hf_deg : f.natDegree = p ^ k := by simp [f]
      have hf_nu : ¬ IsUnit f := not_isUnit_of_natDegree_pos f (by rw [hf_deg]; omega)
      obtain ⟨g₀, hg₀_irr, hg₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hf_mon.ne_zero
      let g : F[X] := g₀ * C g₀.leadingCoeff⁻¹
      have hg_mon : g.Monic := monic_mul_leadingCoeff_inv hg₀_irr.ne_zero
      have hg_irr : Irreducible g := irreducible_mul_leadingCoeff_inv.mpr hg₀_irr
      have hg_dvd : g ∣ f := dvd_trans ⟨C g₀.leadingCoeff, by
        dsimp [g]; rw [mul_assoc, ← C_mul,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg₀_irr.ne_zero), C_1, mul_one]⟩ hg₀_dvd
      let d : ℕ := g.natDegree
      have hd_pos : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg_irr)
      have hd_lt : d < p ^ k := (hN g hg_irr).trans_lt hpk_gt
      let AC := AlgebraicClosure F
      have : CharP AC p := charP_of_injective_algebraMap (algebraMap F AC).injective p
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F AC a) (pow_pos hp.pos k)
      have hα0 : α ≠ 0 := by
        rintro rfl
        rw [zero_pow (pow_ne_zero k hp.ne_zero)] at hα
        exact ha0 ((algebraMap F AC).injective (hα.symm.trans (map_zero _).symm))
      have hf_map : f.map (algebraMap F AC) = (X - C α) ^ (p ^ k) := by
        rw [sub_pow_char_pow, ← C_pow, hα]
        simp [f]
      have hg_dvd_C : g.map (algebraMap F AC) ∣ (X - C α) ^ (p ^ k) := by
        rw [← hf_map]; exact _root_.Polynomial.map_dvd (algebraMap F AC) hg_dvd
      obtain ⟨d', _, hd'_assoc⟩ :=
        (dvd_prime_pow (irreducible_X_sub_C α).prime (p ^ k)).mp hg_dvd_C
      have hg_map_eq : g.map (algebraMap F AC) = (X - C α) ^ d' :=
        eq_of_monic_of_associated (hg_mon.map _) ((monic_X_sub_C α).pow d') hd'_assoc
      have hd'_eq : d' = d := by
        have hdeg := congrArg natDegree hg_map_eq
        rwa [natDegree_map_eq_of_injective (algebraMap F AC).injective,
          natDegree_pow, natDegree_X_sub_C, mul_one, eq_comm] at hdeg
      rw [hd'_eq] at hg_map_eq
      have hev0 := congrArg (eval 0) hg_map_eq
      conv_lhs at hev0 =>
        rw [← map_zero (algebraMap F AC), eval_map_apply, ← coeff_zero_eq_eval_zero]
      rw [eval_pow, eval_sub, eval_X, eval_C, zero_sub] at hev0
      let c : F := (-1 : F) ^ d * g.coeff 0
      have hc_map : algebraMap F AC c = α ^ d := by
        rw [map_mul, map_pow, map_neg, map_one, hev0, ← mul_pow, neg_one_mul, neg_neg]
      obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p ^ k))
      have hr_lt : r < k := by
        by_contra! hkr
        have hpow_le : p ^ k ≤ p ^ r := Nat.pow_le_pow_right hp.pos hkr
        have hgcd_le : Nat.gcd d (p ^ k) ≤ d := Nat.gcd_le_left (p ^ k) hd_pos
        omega
      have hbez :
          (p ^ r : ℤ) = (d : ℤ) * Nat.gcdA d (p ^ k) + (p ^ k : ℤ) * Nat.gcdB d (p ^ k) := by
        rw [← Nat.cast_pow, ← hr_eq]
        exact Nat.gcd_eq_gcd_ab d (p ^ k)
      let b₀ : F := c ^ Nat.gcdA d (p ^ k) * a ^ Nat.gcdB d (p ^ k)
      let b : F := b₀ ^ (p ^ (k - 1 - r))
      refine hno b ?_
      rw [frobenius_def]
      apply (algebraMap F AC).injective
      have hb₀_map : algebraMap F AC b₀ = α ^ (p ^ r) := by
        rw [map_mul, map_zpow₀, map_zpow₀, hc_map, ← hα,
          ← zpow_natCast α d, ← zpow_natCast α (p ^ k), Nat.cast_pow,
          ← zpow_mul α d, ← zpow_mul α ((p : ℤ) ^ k),
          ← zpow_add₀ hα0, ← hbez, ← Nat.cast_pow, zpow_natCast]
      calc algebraMap F AC (b ^ p)
          = (algebraMap F AC b₀) ^ (p ^ (k - 1 - r) * p) := by rw [map_pow, map_pow, ← pow_mul]
        _ = α ^ (p ^ r * (p ^ (k - 1 - r) * p)) := by rw [hb₀_map, ← pow_mul]
        _ = α ^ (p ^ k) := by rw [← pow_succ, ← pow_add, show r + (k - 1 - r + 1) = k by omega]
        _ = algebraMap F AC a := hα
    exact PerfectRing.toPerfectField F p
  · have : CharZero F := CharP.charP_to_charZero F
    exact PerfectField.ofCharZero

/-- If irreducible polynomials over `F` have bounded degree, then `AlgebraicClosure F` is
finite-dimensional over `F`. -/
theorem finiteDimensional_algebraicClosure_of_bdd_irreducible_natDegree {F : Type*} [Field F]
    {N : ℕ} (hN : ∀ p : F[X], Irreducible p → p.natDegree ≤ N) :
    FiniteDimensional F (AlgebraicClosure F) := by
  have : PerfectField F := perfectField_of_bdd_irreducible_natDegree hN
  have : Algebra.IsSeparable F (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  by_contra hnot
  have hstep : ∀ m : ℕ, ∃ K : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F K ∧ m ≤ Module.finrank F K := by
    intro m
    induction m with
    | zero => exact ⟨⊥, inferInstance, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨K, hK_fin, hK_dim⟩ := ih
      have hK_ne : K ≠ ⊤ := fun htop ↦ hnot <| by
        have : FiniteDimensional F (⊤ : IntermediateField F (AlgebraicClosure F)) :=
          htop ▸ hK_fin
        exact Module.Finite.equiv
          (IntermediateField.topEquiv (F := F) (E := AlgebraicClosure F)).toLinearEquiv
      obtain ⟨y, hy⟩ : ∃ y : AlgebraicClosure F, y ∉ K := by
        by_contra! hall; exact hK_ne (top_unique fun x _ ↦ hall x)
      let L : IntermediateField (↥K) (AlgebraicClosure F) := IntermediateField.adjoin (↥K) {y}
      have hy_int : IsIntegral (↥K) y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
      have : FiniteDimensional (↥K) L := IntermediateField.adjoin.finiteDimensional hy_int
      have hL_ne1 : Module.finrank (↥K) L ≠ 1 := by
        dsimp [L]
        rw [IntermediateField.finrank_adjoin_simple_eq_one_iff, IntermediateField.mem_bot]
        rintro ⟨⟨z, hz⟩, rfl⟩; exact hy hz
      have hL_ge2 : 2 ≤ Module.finrank (↥K) L := by
        have hpos := Module.finrank_pos (R := ↥K) (M := L)
        omega
      let K' : IntermediateField F (AlgebraicClosure F) := L.restrictScalars F
      refine ⟨K', FiniteDimensional.trans F (↥K) L, ?_⟩
      have hmul := Module.finrank_mul_finrank F (↥K) L
      have hposK : 0 < Module.finrank F K := Module.finrank_pos
      change m + 1 ≤ Module.finrank F K'
      have hK'_eq : Module.finrank F K' = Module.finrank F L := rfl
      nlinarith
  obtain ⟨K, hK_fin, hK_dim⟩ := hstep (N + 1)
  have : Algebra.IsSeparable F K :=
    Algebra.isSeparable_tower_bot_of_isSeparable F K (AlgebraicClosure F)
  obtain ⟨α, hα⟩ := _root_.Field.exists_primitive_element F K
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hdeg_min : (minpoly F α).natDegree = Module.finrank F K := by
    rw [← IntermediateField.adjoin.finrank hα_int, hα]
    exact (IntermediateField.topEquiv (F := F) (E := K)).toLinearEquiv.finrank_eq
  have hle := hN (minpoly F α) (minpoly.irreducible hα_int)
  omega

/-- A field whose irreducible polynomials have bounded degree is either algebraically closed or
real closed. -/
theorem isAlgClosed_or_isRealClosed_of_bdd_irreducible_natDegree {F : Type*} [Field F] {N : ℕ}
    (hN : ∀ p : F[X], Irreducible p → p.natDegree ≤ N) : IsAlgClosed F ∨ IsRealClosed F := by
  have : FiniteDimensional F (AlgebraicClosure F) :=
    finiteDimensional_algebraicClosure_of_bdd_irreducible_natDegree hN
  by_cases h : IsAlgClosed F
  · exact Or.inl h
  · exact Or.inr ((IsAlgClosed.artin_schreier_tfae F (AlgebraicClosure F)).out 3 4 |>.mp h)

end PaperLib.Field

namespace PaperLib.DivisionRing

section FrobeniusOverRealClosed

open _root_.Polynomial

private lemma exists_mul_self_eq_algebraMap_add_smul_rc {F D : Type*} [Field F] [IsRealClosed F]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] (y : D) :
    ∃ a b : F, y * y = algebraMap F D a + b • y := by
  have hint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have hirr : Irreducible (minpoly F y) := minpoly.irreducible hint
  have hmon : (minpoly F y).Monic := minpoly.monic hint
  have haev : aeval y (minpoly F y) = 0 := minpoly.aeval F y
  rcases natDegree_eq_one_or_two_of_irreducible hirr with h1 | h2
  · have hlin : minpoly F y = X + C ((minpoly F y).coeff 0) := by
      have h := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le h1.le)
      have hlc : (minpoly F y).coeff 1 = 1 := by rw [← h1]; exact hmon.leadingCoeff
      simpa [hlc] using h
    rw [hlin, map_add, aeval_X, aeval_C] at haev
    refine ⟨0, -(minpoly F y).coeff 0, ?_⟩
    have hy0 : y = -algebraMap F D ((minpoly F y).coeff 0) := eq_neg_of_add_eq_zero_left haev
    rw [map_zero, zero_add, neg_smul, Algebra.smul_def, Algebra.commutes, ← mul_neg, ← hy0]
  · have hlc : (minpoly F y).coeff 2 = 1 := by rw [← h2]; exact hmon.leadingCoeff
    have hquad : minpoly F y =
        X ^ 2 + C ((minpoly F y).coeff 1) * X + C ((minpoly F y).coeff 0) := by
      simpa [hlc] using eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le h2.le)
    rw [hquad, map_add, map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C,
      ← Algebra.smul_def] at haev
    refine ⟨-(minpoly F y).coeff 0, -(minpoly F y).coeff 1, ?_⟩
    rw [map_neg, neg_smul, ← sq]
    linear_combination (norm := module) haev

private lemma exists_smul_mul_self_eq_neg_one_rc {F D : Type*} [Field F] [IsRealClosed F]
    [DivisionRing D] [Algebra F D] {u : D} {r : F} (hu : u * u = algebraMap F D r)
    (hbot : u ∉ (⊥ : Subalgebra F D)) : ∃ c : F, (c • u) * (c • u) = -1 := by
  have hnsq : ¬ IsSquare r := by
    rintro ⟨s, rfl⟩
    have hcomm : Commute u (algebraMap F D s) := (Algebra.commutes s u).symm
    have hsq : u * u = algebraMap F D s * algebraMap F D s := by rw [hu, map_mul]
    rcases hcomm.mul_self_eq_mul_self_iff.mp hsq with h0 | h0
    · exact hbot (h0 ▸ Subalgebra.algebraMap_mem _ _)
    · exact hbot (h0 ▸ neg_mem (Subalgebra.algebraMap_mem _ _))
  obtain ⟨t, ht⟩ := IsRealClosed.isSquare_neg_of_not_isSquare hnsq
  have ht0 : t ≠ 0 := by
    rintro rfl
    have hr0 : r = 0 := by linear_combination -ht
    exact hnsq (hr0 ▸ IsSquare.zero)
  refine ⟨t⁻¹, ?_⟩
  rw [smul_mul_smul_comm, hu, Algebra.smul_def, ← map_mul,
    show t⁻¹ * t⁻¹ * r = -1 by
      have : r = -(t * t) := by linear_combination -ht
      rw [this]; field_simp [ht0],
    map_neg, map_one]

/-- **Frobenius's theorem over a real closed field**: every noncommutative finite-dimensional
central division algebra over a real closed field `F` is `F`-algebra isomorphic to `ℍ[F]`. -/
theorem nonempty_algEquiv_quaternion_of_isRealClosed (F D : Type*) [Field F] [IsRealClosed F]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hnc : ¬ IsMulCommutative D) :
    Nonempty (D ≃ₐ[F] ℍ[F]) := by
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
  have hdeg_le : TauCeti.Algebra.deg F D ≤ 2 := by
    obtain ⟨L, hL, _, hdeg⟩ :=
      TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg F D
    let : Field L := hL.toField
    have : FiniteDimensional F L :=
      Module.Finite.of_injective L.val.toLinearMap Subtype.val_injective
    have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
    have : IsAlgClosed (QuadraticAlgebra F (-1) 0) :=
      TauCeti.RealClosure.isAlgClosed_quadraticAlgebra
    let f : L →ₐ[F] QuadraticAlgebra F (-1) 0 := IsAlgClosed.lift
    have hle := f.toLinearMap.finrank_le_finrank_of_injective f.toRingHom.injective
    rwa [QuadraticAlgebra.finrank_eq_two, hdeg] at hle
  have hfin4 : Module.finrank F D = 4 := by
    have hpos := TauCeti.Algebra.deg_pos F D
    have hsq := TauCeti.Algebra.deg_sq F D
    have hne1 : Module.finrank F D ≠ 1 := fun h1 ↦ by
      have hbot := Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr h1
      let e : D ≃ₐ[F] F := Subalgebra.topEquiv.symm.trans
        ((Subalgebra.equivOfEq _ _ hbot.symm).trans (Algebra.botEquiv F D))
      exact hnc ⟨⟨fun x y ↦ e.injective (by simp [mul_comm])⟩⟩
    have hd2 : TauCeti.Algebra.deg F D = 2 := by
      rcases (by omega : TauCeti.Algebra.deg F D = 1 ∨ TauCeti.Algebra.deg F D = 2) with h1 | h2
      · rw [h1, one_pow] at hsq; exact absurd hsq.symm hne1
      · exact h2
    rw [hd2] at hsq; omega
  obtain ⟨y, hy⟩ : ∃ y : D, y ∉ (⊥ : Subalgebra F D) := by
    by_contra! hall
    have hbot : (⊥ : Subalgebra F D) = ⊤ := top_le_iff.mp fun x _ ↦ hall x
    have h1 := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp hbot
    omega
  obtain ⟨a, b, hab⟩ := exists_mul_self_eq_algebraMap_add_smul_rc (F := F) y
  let u := y - algebraMap F D (b / 2)
  have hu : u * u = algebraMap F D (a + (b / 2) * (b / 2)) := by
    have hcy : algebraMap F D (b / 2) * y = (b / 2) • y := (Algebra.smul_def _ _).symm
    have hyc : y * algebraMap F D (b / 2) = (b / 2) • y := by rw [← Algebra.commutes, hcy]
    calc u * u = y * y - y * algebraMap F D (b / 2) - algebraMap F D (b / 2) * y +
            algebraMap F D (b / 2) * algebraMap F D (b / 2) := by dsimp [u]; noncomm_ring
      _ = algebraMap F D a + b • y - (b / 2) • y - (b / 2) • y +
            algebraMap F D (b / 2 * (b / 2)) := by rw [hab, hyc, hcy, map_mul]
      _ = algebraMap F D (a + b / 2 * (b / 2)) := by rw [map_add]; module
  have hune : u ∉ (⊥ : Subalgebra F D) := fun hu_mem ↦
    hy ((show y = u + algebraMap F D (b / 2) from by simp [u]) ▸
      add_mem hu_mem (Subalgebra.algebraMap_mem _ _))
  obtain ⟨ci, hci⟩ := exists_smul_mul_self_eq_neg_one_rc hu hune
  let i : D := ci • u
  have hinotbot : i ∉ (⊥ : Subalgebra F D) := fun him ↦ by
    obtain ⟨t, ht⟩ := Algebra.mem_bot.mp him
    have hsq : algebraMap F D (t * t) = algebraMap F D (-1) := by
      rw [map_mul, ht, hci, map_neg, map_one]
    exact IsRealClosed.not_isSquare_neg_one ⟨t, (algebraMap F D).injective hsq |>.symm⟩
  obtain ⟨x, hx⟩ : ∃ x : D, x * i ≠ i * x := by
    by_contra! hall
    exact hinotbot ((Algebra.IsCentral.center_eq_bot F D) ▸
      Subalgebra.mem_center_iff.mpr fun c ↦ hall c)
  let j₀ := x + i * x * i
  have hij₀ : i * j₀ = i * x - x * i := by
    have hstep : i * (i * x * i) = -(x * i) := by
      rw [← mul_assoc, ← mul_assoc, hci, neg_one_mul, neg_mul]
    rw [mul_add, hstep, ← sub_eq_add_neg]
  have hj₀i : j₀ * i = x * i - i * x := by
    have hstep : i * x * i * i = -(i * x) := by rw [mul_assoc, hci, mul_neg_one]
    rw [add_mul, hstep, ← sub_eq_add_neg]
  have hanti₀ : i * j₀ = -(j₀ * i) := by rw [hij₀, hj₀i]; abel
  have hj₀i_neg : j₀ * i = -(i * j₀) := by rw [hij₀, hj₀i]; abel
  have hij₀_ne : i * j₀ ≠ 0 := by rw [hij₀]; exact sub_ne_zero.mpr hx.symm
  have hcomm_j₀ : i * (j₀ * j₀) = j₀ * j₀ * i := by
    calc i * (j₀ * j₀) = i * j₀ * j₀ := (mul_assoc _ _ _).symm
      _ = -(j₀ * i) * j₀ := by rw [hanti₀]
      _ = -(j₀ * (i * j₀)) := by rw [neg_mul, mul_assoc]
      _ = -(j₀ * -(j₀ * i)) := by rw [hanti₀]
      _ = j₀ * j₀ * i := by rw [mul_neg, neg_neg, ← mul_assoc]
  obtain ⟨aj, bj, hbj⟩ := exists_mul_self_eq_algebraMap_add_smul_rc (F := F) j₀
  have hbj0 : bj = 0 := by
    have h1 : i * (j₀ * j₀) = algebraMap F D aj * i + bj • (i * j₀) := by
      rw [hbj, mul_add, mul_smul_comm, ← Algebra.commutes]
    have h2 : j₀ * j₀ * i = algebraMap F D aj * i - bj • (i * j₀) := by
      rw [hbj, add_mul, smul_mul_assoc, hj₀i_neg, smul_neg, ← sub_eq_add_neg]
    rw [h1, h2, sub_eq_add_neg] at hcomm_j₀
    exact (smul_eq_zero.mp (CharZero.eq_neg_self_iff.mp (add_left_cancel hcomm_j₀))).resolve_right
      hij₀_ne
  rw [hbj0, zero_smul, add_zero] at hbj
  have hj₀notbot : j₀ ∉ (⊥ : Subalgebra F D) := fun hmem ↦ by
    obtain ⟨t, ht⟩ := Algebra.mem_bot.mp hmem
    have hcomm' : i * j₀ = j₀ * i := by rw [← ht]; exact (Algebra.commutes t i).symm
    exact hij₀_ne (CharZero.eq_neg_self_iff.mp (hanti₀.trans (by rw [hcomm'])))
  obtain ⟨cj, hcj⟩ := exists_smul_mul_self_eq_neg_one_rc hbj hj₀notbot
  let j := cj • j₀
  have hanti : j * i = -(i * j) := by
    dsimp [j]
    rw [smul_mul_assoc, hj₀i_neg, smul_neg, ← mul_smul_comm]
  let q : QuaternionAlgebra.Basis D (-1 : F) 0 (-1) :=
    { i := i, j := j, k := i * j
      i_mul_i := by rw [hci]; simp
      j_mul_j := by rw [hcj]; simp
      i_mul_j := rfl
      j_mul_i := by rw [hanti]; simp }
  let : DivisionRing ℍ[F] := PaperLib.Quaternion.divisionRingOfIsRealClosed F
  let f : ℍ[F] →ₐ[F] D := q.liftHom
  have hinj : Function.Injective f := f.toRingHom.injective
  have hfr : Module.finrank F ℍ[F] = Module.finrank F D := by
    rw [_root_.Quaternion.finrank_eq_four, hfin4]
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hfr).mp hinj
  exact ⟨(AlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end FrobeniusOverRealClosed

section BaerAndTFAE

open _root_.Polynomial PaperLib.Polynomial
open scoped IsMulCommutative

/-- **Baer's Theorem**: if `D` is a noncommutative finite-dimensional central division algebra over
a field `F`, and every nonconstant polynomial in `F[X]` has a root in `D`, then `F` is real closed
and `D` is `F`-algebra isomorphic to the Hamilton quaternions `ℍ[F]`. -/
theorem isRealClosed_and_nonempty_algEquiv_quaternion_of_forall_root_center
    (F D : Type*) [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hnc : ¬ IsMulCommutative D)
    (hroot : ∀ p : F[X], 0 < p.natDegree → ∃ r : D, _root_.Polynomial.aeval r p = 0) :
    IsRealClosed F ∧ Nonempty (D ≃ₐ[F] ℍ[F]) := by
  have hbdd : ∀ p : F[X], Irreducible p → p.natDegree ≤ Module.finrank F D := by
    intro p hp
    have hp_pos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
    obtain ⟨r, hr⟩ := hroot p hp_pos
    let L : Subalgebra F D := Algebra.adjoin F ({r} : Set D)
    have : IsDomain L := Subalgebra.isDomain L
    have hfield : IsField L := IsField.of_isDomain_of_finite F L
    let : Field L := hfield.toField
    let rL : L := ⟨r, Algebra.self_mem_adjoin_singleton F r⟩
    have hrL : _root_.Polynomial.aeval rL p = 0 := Subtype.ext (by simpa [rL] using hr)
    have : IsIntegral F rL := Algebra.IsIntegral.isIntegral rL
    have hp_mon : (p * C p.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hp.ne_zero
    have hp_irr : Irreducible (p * C p.leadingCoeff⁻¹) :=
      irreducible_mul_leadingCoeff_inv.mpr hp
    have hmin_eq : minpoly F rL = p * C p.leadingCoeff⁻¹ :=
      (minpoly.eq_of_irreducible_of_monic hp_irr (by simp [hrL]) hp_mon).symm
    have hdeg_eq : p.natDegree = (minpoly F rL).natDegree := by
      rw [hmin_eq, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]
    have hsub_deg : (minpoly F rL).natDegree ≤ Module.finrank F L := minpoly.natDegree_le rL
    exact hdeg_eq ▸ hsub_deg.trans (Submodule.finrank_le L.toSubmodule)
  rcases PaperLib.Field.isAlgClosed_or_isRealClosed_of_bdd_irreducible_natDegree hbdd with
    halg | hrc
  · exfalso
    obtain ⟨e⟩ := _root_.DivisionRing.exists_algEquiv_of_isAlgClosed F D
    exact hnc ⟨⟨fun x y ↦ e.injective (by simp [mul_comm])⟩⟩
  · exact ⟨hrc, nonempty_algEquiv_quaternion_of_isRealClosed F D hnc⟩

/-- **Niven–Jacobson–Baer Theorem (`List.TFAE`)**: for a finite-dimensional central division
algebra `D` over a field `F`, the following are equivalent:
1. `D` is centrally algebraically closed (`PaperLib.DivisionRing.IsCentrallyAlgClosed D`);
2. `D` is right algebraically closed (`PaperLib.DivisionRing.IsRightAlgClosed D`);
3. `D` is left algebraically closed (`PaperLib.DivisionRing.IsLeftAlgClosed D`);
4. every positive-degree polynomial over the center `F` has a root in `D`;
5. either `F` is algebraically closed and `D ≃ₐ[F] F`, or `F` is real closed and `D ≃ₐ[F] ℍ[F]`.
-/
theorem nivenJacobsonBaer_tfae (F D : Type*) [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] :
    [IsCentrallyAlgClosed D,
     IsRightAlgClosed D,
     IsLeftAlgClosed D,
     ∀ p : F[X], 0 < p.natDegree → ∃ r : D, _root_.Polynomial.aeval r p = 0,
     (IsAlgClosed F ∧ Nonempty (D ≃ₐ[F] F)) ∨
       (IsRealClosed F ∧ Nonempty (D ≃ₐ[F] ℍ[F]))].TFAE := by
  tfae_have 1 → 2 := fun h ↦ h.isRightAlgClosed
  tfae_have 2 → 4 := fun h p hp ↦ by
    have hmap : 0 < (p.map (algebraMap F D)).natDegree := by
      rwa [natDegree_map_eq_of_injective (algebraMap F D).injective]
    obtain ⟨r, hr⟩ := h (p.map (algebraMap F D)) hmap
    exact ⟨r, by simpa [eval_map_algebraMap] using hr⟩
  tfae_have 3 → 4 := fun h p hp ↦ by
    have hmap : 0 < (p.map (algebraMap F D)).natDegree := by
      rwa [natDegree_map_eq_of_injective (algebraMap F D).injective]
    obtain ⟨r, hr⟩ := h (p.map (algebraMap F D)) hmap
    refine ⟨r, ?_⟩
    rw [← eval_map_algebraMap]
    have heq : evalLeft (p.map (algebraMap F D)) r = (p.map (algebraMap F D)).eval r := by
      rw [evalLeft, eval_eq_sum, sum_def, sum_def]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [coeff_map, Algebra.commutes]
    exact heq ▸ hr
  tfae_have 4 → 5 := fun h ↦ by
    by_cases hcomm : IsMulCommutative D
    · have hbot : (⊥ : Subalgebra F D) = ⊤ := by
        rw [← Algebra.IsCentral.center_eq_bot F D]
        exact top_le_iff.mp fun x _ ↦ Subalgebra.mem_center_iff.mpr fun y ↦ mul_comm y x
      let e : D ≃ₐ[F] F := Subalgebra.topEquiv.symm.trans
        ((Subalgebra.equivOfEq _ _ hbot.symm).trans (Algebra.botEquiv F D))
      refine Or.inl ⟨IsAlgClosed.of_exists_root F fun p _ hp_irr ↦ ?_, ⟨e⟩⟩
      have hp_pos : 0 < p.natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp_irr)
      obtain ⟨r, hr⟩ := h p hp_pos
      refine ⟨e r, ?_⟩
      have hev : _root_.Polynomial.aeval (e r) p = 0 := by rw [aeval_algHom_apply, hr, map_zero]
      simpa [_root_.Polynomial.aeval_def, _root_.Polynomial.eval₂_at_apply] using hev
    · exact Or.inr (isRealClosed_and_nonempty_algEquiv_quaternion_of_forall_root_center F D hcomm h)
  tfae_have 5 → 1 := by
    rintro (⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩)
    · exact (PaperLib.RingEquiv.isCentrallyAlgClosed_iff e.toRingEquiv).mpr
        IsCentrallyAlgClosed.of_isAlgClosed
    · let : DivisionRing ℍ[F] := PaperLib.Quaternion.divisionRingOfIsRealClosed F
      exact (PaperLib.RingEquiv.isCentrallyAlgClosed_iff e.toRingEquiv).mpr
        (PaperLib.Quaternion.isCentrallyAlgClosed_divisionRingOfIsRealClosed F)
  tfae_have 5 → 3 := by
    rintro (⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩)
    · exact (PaperLib.RingEquiv.isLeftAlgClosed_iff e.toRingEquiv).mpr
        IsLeftAlgClosed.of_isAlgClosed
    · let : DivisionRing ℍ[F] := PaperLib.Quaternion.divisionRingOfIsRealClosed F
      exact (PaperLib.RingEquiv.isLeftAlgClosed_iff e.toRingEquiv).mpr
        (PaperLib.Quaternion.isLeftAlgClosed_divisionRingOfIsRealClosed F)
  tfae_finish

end BaerAndTFAE

end PaperLib.DivisionRing

/-! ### 5. Concrete witnesses on `ℂ`, `ℝ`, and `ℍ[ℝ]` -/

section Witnesses

namespace PaperLib.DivisionRing

/-- Positive witness: `ℂ` is right algebraically closed. -/
theorem isRightAlgClosed_complex : IsRightAlgClosed ℂ :=
  IsRightAlgClosed.of_isAlgClosed

/-- Positive witness: `ℂ` is centrally algebraically closed. -/
theorem isCentrallyAlgClosed_complex : IsCentrallyAlgClosed ℂ :=
  IsCentrallyAlgClosed.of_isAlgClosed

/-- Separating negative witness: `ℝ` is not right algebraically closed, since `X ^ 2 + 1` has no
real root. -/
theorem not_isRightAlgClosed_real : ¬ IsRightAlgClosed ℝ := by
  intro h
  have hdeg : (_root_.Polynomial.X ^ 2 + 1 : _root_.Polynomial ℝ).natDegree = 2 := by
    compute_degree!
  obtain ⟨r, hr⟩ := h (_root_.Polynomial.X ^ 2 + 1) (by omega)
  simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_X_pow,
    _root_.Polynomial.eval_one] at hr
  nlinarith [sq_nonneg r]

end PaperLib.DivisionRing

namespace PaperLib.Quaternion

/-- Positive witness: the Hamilton quaternions `ℍ[ℝ]` are right algebraically closed. -/
theorem isRightAlgClosed_real : PaperLib.DivisionRing.IsRightAlgClosed ℍ[ℝ] :=
  isRightAlgClosed_of_isRealClosed ℝ

/-- Positive witness: the Hamilton quaternions `ℍ[ℝ]` are left algebraically closed. -/
theorem isLeftAlgClosed_real : PaperLib.DivisionRing.IsLeftAlgClosed ℍ[ℝ] :=
  isLeftAlgClosed_of_isRealClosed ℝ

/-- Positive witness: the Hamilton quaternions `ℍ[ℝ]` are centrally algebraically closed. -/
theorem isCentrallyAlgClosed_real : PaperLib.DivisionRing.IsCentrallyAlgClosed ℍ[ℝ] :=
  isCentrallyAlgClosed_of_isRealClosed ℝ

end PaperLib.Quaternion

end Witnesses
