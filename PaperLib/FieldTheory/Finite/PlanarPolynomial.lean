module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import PaperLib.FieldTheory.Finite.PlanarFunction.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Dembowski–Ostrom Polynomials, Planar Polynomials, and Monomial Planarity Criteria

This module extends `PaperLib.FieldTheory.Finite.PlanarFunction.Basic` with the algebraic theory
of Dembowski–Ostrom polynomials, normalized finite-difference polynomials, Weng–Zeng
image-cardinality criteria, and Coulter–Matthews composition and monomial planarity theorems over
commutative rings and finite fields:

1. **Dembowski–Ostrom polynomials (`PaperLib.Polynomial.IsDembowskiOstrom`)**: univariate
   polynomials whose nonzero coefficients lie exclusively in degrees of the form $p^i + p^j$,
   together with closure under addition, negation, subtraction, scalar multiplication, Frobenius
   power composition, ring homomorphisms, and $p$-th powers in characteristic $p$, as well as
   parity properties at $0$ and $-x$.
2. **Difference polynomials (`PaperLib.Polynomial.differencePoly`)**: the normalized difference
   polynomial $\Delta_f(X, \varepsilon) = f(X + \varepsilon) - f(X) - f(\varepsilon)$, its
   algebraic linearity and symmetry laws, the fact that $\Delta_f(X, \varepsilon)$ is
   $p$-linearized when $f$ is Dembowski–Ostrom in characteristic $p$, and the characteristic-$p$
   polarization identity $\Delta_f(x + y, x - y) = 2(f(x) - f(y))$.
3. **Linearized permutation criterion**: over a finite commutative ring of prime characteristic
   $p$, a $p$-linearized polynomial is a permutation polynomial if and only if $0$ is its only
   root (the Lidl–Niederreiter criterion).
4. **Planar equivalence invariance**: additional equivalence laws for `PaperLib.Polynomial.IsPlanar`
   (defined in `PaperLib.FieldTheory.Finite.PlanarFunction.Basic`), including invertible affine
   input substitutions, ring isomorphisms, addition of $p$-linearized polynomials, and Frobenius
   power precomposition, together with nonexistence of planar polynomials in characteristic $2$.
5. **Weng–Zeng and Coulter–Matthews characterizations**: for Dembowski–Ostrom polynomials over
   finite fields of odd characteristic, equivalence of planarity with nonvanishing of nonzero
   differences, the $2$-to-$1$ value-collision law $f(x) = f(y) \iff x = \pm y$, and the maximal
   image-cardinality criteria of Weng and Zeng; the Coulter–Matthews composition theorem for
   postcomposition by a $p$-linearized polynomial; and the Coulter–Matthews classification of
   planar Dembowski–Ostrom monomials $b X^{p^n (p^\alpha + 1)}$ over $\mathbb{F}_{p^e}$ by the
   parity of $e / \gcd(\alpha, e)$.

## Main declarations

* `PaperLib.Polynomial.IsDembowskiOstrom`, `PaperLib.Polynomial.isDembowskiOstrom_def`,
  `PaperLib.Polynomial.isDembowskiOstrom_iff`: Dembowski–Ostrom predicate and closure API.
* `PaperLib.Polynomial.differencePoly`, `PaperLib.Polynomial.differencePoly_def`,
  `PaperLib.Polynomial.eval_differencePoly`,
  `PaperLib.Polynomial.IsDembowskiOstrom.isQLinearized_differencePoly`,
  `PaperLib.Polynomial.IsDembowskiOstrom.eval_differencePoly_add_sub`: normalized difference
  polynomials and characteristic-$p$ polarization for Dembowski–Ostrom polynomials.
* `PaperLib.Polynomial.IsQLinearized.isPermutation_iff_eq_zero_of_eval_eq_zero`: kernel criterion
  for permutation $p$-linearized polynomials over finite commutative rings of prime
  characteristic.
* `PaperLib.Polynomial.isPlanar_iff_differencePoly`, `PaperLib.Polynomial.isPlanar_C_mul_iff`,
  `PaperLib.Polynomial.isPlanar_comp_affine_iff`,
  `PaperLib.Polynomial.isPlanar_map_iff_of_ringEquiv`,
  `PaperLib.Polynomial.IsPlanar.not_char_two`,
  `PaperLib.Polynomial.isPlanar_comp_X_pow_prime_pow_iff`: normalized-difference bridge,
  equivalence invariance, and characteristic-$2$ obstruction.
* `PaperLib.Polynomial.IsDembowskiOstrom.isPlanar_iff_forall_difference_ne_zero`,
  `PaperLib.Polynomial.IsDembowskiOstrom.isPlanar_iff_eval_eq_iff`,
  `PaperLib.Polynomial.IsDembowskiOstrom.isPlanar_iff_card_image_univ`,
  `PaperLib.Polynomial.IsDembowskiOstrom.isPlanar_iff_card_image_erase_zero_and_no_nonzero_root`:
  Weng–Zeng characterizations of planar Dembowski–Ostrom polynomials in odd characteristic.
* `PaperLib.Polynomial.IsQLinearized.isPlanar_comp_iff`,
  `PaperLib.FiniteField.isPlanar_X_pow_prime_pow_add_one_iff`,
  `PaperLib.FiniteField.isPlanar_C_mul_X_pow_add_one_iff`,
  `PaperLib.FiniteField.isPlanar_C_mul_X_pow_prime_pow_mul_add_one_iff`: Coulter–Matthews
  composition and monomial planarity criteria.

## References

* P. Dembowski and T. G. Ostrom, *Planes of order n with collineation groups of order n²*,
  Mathematische Zeitschrift (1968), doi:10.1007/bf01111042.
* R. S. Coulter and R. W. Matthews, *Planar Functions and Planes of Lenz-Barlotti Class II*,
  Designs, Codes and Cryptography (1997), doi:10.1023/a:1008292303803.
* G. Weng and X. Zeng, *Further results on planar DO functions and commutative semifields*,
  Designs, Codes and Cryptography (2012), doi:10.1007/s10623-011-9564-3.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications, Cambridge University Press (1997), doi:10.1017/cbo9780511525926.
-/

public section

namespace PaperLib

open Finset
open _root_.Polynomial
open scoped _root_.Polynomial

/-! ### 1. Dembowski–Ostrom Polynomials and Difference Polynomials -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- A polynomial $f \in R[X]$ is *Dembowski–Ostrom* (relative to a base $p \in \mathbb{N}$) if
every nonzero coefficient occurs in a degree of the form $p^i + p^j$ for $i, j \in \mathbb{N}$. -/
def IsDembowskiOstrom (p : ℕ) (f : R[X]) : Prop :=
  ∀ n : ℕ, f.coeff n ≠ 0 → ∃ i j : ℕ, n = p ^ i + p ^ j

/-- Explicit definitional unfolding of `PaperLib.Polynomial.IsDembowskiOstrom`. -/
theorem isDembowskiOstrom_def (p : ℕ) (f : R[X]) :
    IsDembowskiOstrom p f = ∀ n : ℕ, f.coeff n ≠ 0 → ∃ i j : ℕ, n = p ^ i + p ^ j := by rfl

/-- Equivalence characterization of `PaperLib.Polynomial.IsDembowskiOstrom`. -/
@[grind =]
theorem isDembowskiOstrom_iff {p : ℕ} {f : R[X]} :
    IsDembowskiOstrom p f ↔ ∀ n : ℕ, f.coeff n ≠ 0 → ∃ i j : ℕ, n = p ^ i + p ^ j := by rfl

/-- The zero polynomial is Dembowski–Ostrom for every base $p$. -/
theorem IsDembowskiOstrom.zero (p : ℕ) : IsDembowskiOstrom p (0 : R[X]) := by
  simp [isDembowskiOstrom_iff]

/-- Sums of Dembowski–Ostrom polynomials are Dembowski–Ostrom. -/
theorem IsDembowskiOstrom.add {p : ℕ} {f g : R[X]}
    (hf : IsDembowskiOstrom p f) (hg : IsDembowskiOstrom p g) :
    IsDembowskiOstrom p (f + g) := by
  intro n hn
  rw [coeff_add] at hn
  by_cases hfn : f.coeff n = 0
  · exact hg n (by simpa [hfn] using hn)
  · exact hf n hfn

/-- Finite sums of Dembowski–Ostrom polynomials are Dembowski–Ostrom. -/
theorem IsDembowskiOstrom.sum {ι : Type*} {p : ℕ} (s : Finset ι) {g : ι → R[X]}
    (hg : ∀ i ∈ s, IsDembowskiOstrom p (g i)) :
    IsDembowskiOstrom p (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsDembowskiOstrom.zero p
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Scalar multiples of Dembowski–Ostrom polynomials are Dembowski–Ostrom. -/
theorem IsDembowskiOstrom.smul {M : Type*} [Semiring M] [Module M R]
    {p : ℕ} {f : R[X]} (hf : IsDembowskiOstrom p f) (c : M) :
    IsDembowskiOstrom p (c • f) := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_smul_apply] at hn
  exact hf n (right_ne_zero_of_smul hn)

/-- Left multiplication by `C a` preserves `PaperLib.Polynomial.IsDembowskiOstrom`. -/
theorem IsDembowskiOstrom.C_mul {p : ℕ} {f : R[X]} (hf : IsDembowskiOstrom p f) (a : R) :
    IsDembowskiOstrom p (C a * f) := by
  rw [← smul_eq_C_mul]
  exact hf.smul a

/-- A monomial of degree $p^i + p^j$ is Dembowski–Ostrom. -/
theorem IsDembowskiOstrom.monomial (p i j : ℕ) (a : R) :
    IsDembowskiOstrom p (_root_.Polynomial.monomial (p ^ i + p ^ j) a) := by
  intro n hn
  rw [coeff_monomial_apply] at hn
  split_ifs at hn with h
  · exact ⟨i, j, h.symm⟩
  · exact False.elim (hn rfl)

/-- Every term `C a * X ^ (p ^ i + p ^ j)` is Dembowski–Ostrom. -/
theorem IsDembowskiOstrom.C_mul_X_pow (p i j : ℕ) (a : R) :
    IsDembowskiOstrom p (C a * X ^ (p ^ i + p ^ j)) := by
  rw [C_mul_X_pow_eq_monomial]
  exact IsDembowskiOstrom.monomial p i j a

/-- Every pure power `X ^ (p ^ i + p ^ j)` is Dembowski–Ostrom. -/
theorem IsDembowskiOstrom.X_pow (p i j : ℕ) :
    IsDembowskiOstrom p (X ^ (p ^ i + p ^ j) : R[X]) := by
  simpa only [map_one, one_mul] using IsDembowskiOstrom.C_mul_X_pow p i j (1 : R)

/-- Mapping a Dembowski–Ostrom polynomial along a semiring homomorphism preserves
`PaperLib.Polynomial.IsDembowskiOstrom`. -/
theorem IsDembowskiOstrom.map {S : Type*} [Semiring S] (φ : R →+* S) {p : ℕ} {f : R[X]}
    (hf : IsDembowskiOstrom p f) : IsDembowskiOstrom p (f.map φ) := by
  intro n hn
  rw [coeff_map] at hn
  exact hf n fun h0 ↦ hn (by rw [h0, map_zero])

/-- Precomposing a Dembowski–Ostrom polynomial with $X^{p^n}$ preserves
`PaperLib.Polynomial.IsDembowskiOstrom`. -/
theorem IsDembowskiOstrom.comp_X_pow_pow {p : ℕ} {f : R[X]} (hf : IsDembowskiOstrom p f) (n : ℕ) :
    IsDembowskiOstrom p (f.comp (X ^ p ^ n)) := by
  rw [_root_.Polynomial.comp_eq_sum_left, _root_.Polynomial.sum_def]
  refine IsDembowskiOstrom.sum f.support fun k hk ↦ ?_
  rcases hf k (_root_.Polynomial.mem_support_iff.mp hk) with ⟨i, j, rfl⟩
  rw [← pow_mul, mul_add, ← pow_add, ← pow_add]
  exact IsDembowskiOstrom.C_mul_X_pow p (n + i) (n + j) (f.coeff (p ^ i + p ^ j))

/-- For $p > 0$, every Dembowski–Ostrom polynomial has zero constant term. -/
theorem IsDembowskiOstrom.coeff_zero {p : ℕ} (hp : 0 < p) {f : R[X]}
    (hf : IsDembowskiOstrom p f) : f.coeff 0 = 0 := by
  by_contra h0
  rcases hf 0 h0 with ⟨i, j, h⟩
  have hi : 0 < p ^ i := pow_pos hp i
  omega

/-- For $p > 0$, every Dembowski–Ostrom polynomial vanishes at $0$. -/
theorem IsDembowskiOstrom.eval_zero {p : ℕ} (hp : 0 < p) {f : R[X]}
    (hf : IsDembowskiOstrom p f) : f.eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  exact hf.coeff_zero hp

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

private lemma isQLinearized_sum {ι : Type*} {q : ℕ} (s : Finset ι) {g : ι → R[X]}
    (hg : ∀ i ∈ s, _root_.Polynomial.IsQLinearized q (g i)) :
    _root_.Polynomial.IsQLinearized q (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Over a commutative semiring of prime characteristic $p$, the $p$-th power of a
Dembowski–Ostrom polynomial is Dembowski–Ostrom. -/
theorem IsDembowskiOstrom.pow_prime {p : ℕ} [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsDembowskiOstrom p f) : IsDembowskiOstrom p (f ^ p) := by
  nth_rw 1 [f.as_sum_support]
  rw [sum_pow_char]
  refine IsDembowskiOstrom.sum f.support fun k hk ↦ ?_
  rcases hf k (_root_.Polynomial.mem_support_iff.mp hk) with ⟨i, j, rfl⟩
  rw [monomial_pow, add_mul, ← pow_succ, ← pow_succ]
  exact IsDembowskiOstrom.monomial p (i + 1) (j + 1) (f.coeff (p ^ i + p ^ j) ^ p)

/-- Over a commutative semiring of prime characteristic $p$, evaluation of a $p$-linearized
polynomial is additive. -/
theorem IsQLinearized.eval_add_of_charP {p : ℕ} [Fact p.Prime] [CharP R p]
    {L : R[X]} (hL : _root_.Polynomial.IsQLinearized p L) (x y : R) :
    L.eval (x + y) = L.eval x + L.eval y := by
  simp only [eval_eq_sum, _root_.Polynomial.sum_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rcases hL m (_root_.Polynomial.mem_support_iff.mp hm) with ⟨i, rfl⟩
  rw [add_pow_char_pow, mul_add]

end CommSemiring

section Ring

variable {R : Type*} [Ring R]

/-- Negation preserves `PaperLib.Polynomial.IsDembowskiOstrom`. -/
theorem IsDembowskiOstrom.neg {p : ℕ} {f : R[X]} (hf : IsDembowskiOstrom p f) :
    IsDembowskiOstrom p (-f) := by
  intro n hn
  rw [coeff_neg, neg_ne_zero] at hn
  exact hf n hn

/-- Subtraction preserves `PaperLib.Polynomial.IsDembowskiOstrom`. -/
theorem IsDembowskiOstrom.sub {p : ℕ} {f g : R[X]}
    (hf : IsDembowskiOstrom p f) (hg : IsDembowskiOstrom p g) :
    IsDembowskiOstrom p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- For an odd base $p$, every Dembowski–Ostrom polynomial is an even function:
$f(-x) = f(x)$. -/
theorem IsDembowskiOstrom.eval_neg {p : ℕ} (hp : Odd p) {f : R[X]}
    (hf : IsDembowskiOstrom p f) (x : R) : f.eval (-x) = f.eval x := by
  simp only [eval_eq_sum, _root_.Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rcases hf n (_root_.Polynomial.mem_support_iff.mp hn) with ⟨i, j, rfl⟩
  rw [((hp.pow).add_odd hp.pow).neg_pow]

/-- The normalized finite-difference polynomial
$\Delta_f(X, \varepsilon) = f(X + \varepsilon) - f(X) - f(\varepsilon)$. -/
noncomputable def differencePoly (f : R[X]) (ε : R) : R[X] :=
  f.comp (X + C ε) - f - C (f.eval ε)

/-- Explicit definitional unfolding of `PaperLib.Polynomial.differencePoly`. -/
theorem differencePoly_def (f : R[X]) (ε : R) :
    differencePoly f ε = f.comp (X + C ε) - f - C (f.eval ε) := by rfl

/-- The difference polynomial of the zero polynomial is zero. -/
@[simp] theorem differencePoly_zero (ε : R) : differencePoly (0 : R[X]) ε = 0 := by
  simp [differencePoly_def]

/-- The difference polynomial of a constant polynomial `C c` is `-C c`. -/
@[simp] theorem differencePoly_C (c ε : R) : differencePoly (C c : R[X]) ε = -C c := by
  simp [differencePoly_def]

/-- The difference polynomial of the linear indeterminate `X` is zero. -/
@[simp] theorem differencePoly_X (ε : R) : differencePoly (X : R[X]) ε = 0 := by
  simp [differencePoly_def]

/-- The difference polynomial operator is additive in the polynomial argument. -/
theorem differencePoly_add (f g : R[X]) (ε : R) :
    differencePoly (f + g) ε = differencePoly f ε + differencePoly g ε := by
  simp only [differencePoly_def, add_comp, eval_add, map_add]; abel

/-- The difference polynomial operator commutes with negation. -/
theorem differencePoly_neg (f : R[X]) (ε : R) :
    differencePoly (-f) ε = -differencePoly f ε := by
  simp only [differencePoly_def, neg_comp, eval_neg, map_neg]; abel

/-- The difference polynomial operator commutes with subtraction. -/
theorem differencePoly_sub (f g : R[X]) (ε : R) :
    differencePoly (f - g) ε = differencePoly f ε - differencePoly g ε := by
  rw [sub_eq_add_neg, differencePoly_add, differencePoly_neg, ← sub_eq_add_neg]

/-- Adding a constant `C c` shifts `differencePoly` by `-C c`. -/
theorem differencePoly_add_C (f : R[X]) (c ε : R) :
    differencePoly (f + C c) ε = differencePoly f ε - C c := by
  rw [differencePoly_add, differencePoly_C, ← sub_eq_add_neg]

/-- The difference polynomial operator distributes over finite sums. -/
theorem differencePoly_sum {ι : Type*} (s : Finset ι) (g : ι → R[X]) (ε : R) :
    differencePoly (∑ i ∈ s, g i) ε = ∑ i ∈ s, differencePoly (g i) ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, differencePoly_add, ih, Finset.sum_insert ha]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluation formula for `PaperLib.Polynomial.differencePoly`. -/
@[simp]
theorem eval_differencePoly (f : R[X]) (ε x : R) :
    (differencePoly f ε).eval x = f.eval (x + ε) - f.eval x - f.eval ε := by
  simp [differencePoly_def, eval_comp]

/-- Left multiplication by `C a` commutes with `PaperLib.Polynomial.differencePoly`. -/
theorem differencePoly_C_mul (a : R) (f : R[X]) (ε : R) :
    differencePoly (C a * f) ε = C a * differencePoly f ε := by
  simp only [differencePoly_def, mul_comp, C_comp, eval_mul, eval_C, map_mul]; ring

/-- Mapping coefficients along a ring homomorphism commutes with
`PaperLib.Polynomial.differencePoly`. -/
theorem differencePoly_map {S : Type*} [CommRing S] (φ : R →+* S) (f : R[X]) (ε : R) :
    differencePoly (f.map φ) (φ ε) = (differencePoly f ε).map φ := by
  have heval : (f.map φ).eval (φ ε) = φ (f.eval ε) := by
    simp [eval_map]
  simp only [differencePoly_def, _root_.Polynomial.map_sub, _root_.Polynomial.map_comp,
    _root_.Polynomial.map_add, _root_.Polynomial.map_X, _root_.Polynomial.map_C, heval]

/-- Symmetry of evaluated difference polynomials:
$\Delta_f(x, y) = \Delta_f(y, x)$ for every $f \in R[X]$. -/
theorem eval_differencePoly_symm (f : R[X]) (x y : R) :
    (differencePoly f y).eval x = (differencePoly f x).eval y := by
  simp only [eval_differencePoly, add_comm x y]; ring

section CharP

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- Over a commutative ring of prime characteristic $p$, evaluation of a $p$-linearized
polynomial commutes with negation. -/
theorem IsQLinearized.eval_neg_of_charP {L : R[X]} (hL : _root_.Polynomial.IsQLinearized p L)
    (x : R) :
    L.eval (-x) = -L.eval x := by
  have h0 : L.eval (-x) + L.eval x = 0 := by
    rw [← IsQLinearized.eval_add_of_charP hL, neg_add_cancel,
      hL.eval_zero (Fact.out : p.Prime).one_lt]
  exact eq_neg_of_add_eq_zero_left h0

/-- Over a commutative ring of prime characteristic $p$, evaluation of a $p$-linearized
polynomial commutes with subtraction. -/
theorem IsQLinearized.eval_sub_of_charP {L : R[X]} (hL : _root_.Polynomial.IsQLinearized p L)
    (x y : R) :
    L.eval (x - y) = L.eval x - L.eval y := by
  rw [sub_eq_add_neg, IsQLinearized.eval_add_of_charP hL, IsQLinearized.eval_neg_of_charP hL,
    ← sub_eq_add_neg]

/-- Over a commutative ring of prime characteristic $p$, the difference polynomial of any
$p$-linearized polynomial is identically zero. -/
theorem IsQLinearized.differencePoly_eq_zero {L : R[X]} (hL : _root_.Polynomial.IsQLinearized p L)
    (ε : R) :
    differencePoly L ε = 0 := by
  nth_rw 1 [L.as_sum_support]
  rw [differencePoly_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rcases hL m (_root_.Polynomial.mem_support_iff.mp hm) with ⟨i, rfl⟩
  rw [← C_mul_X_pow_eq_monomial, differencePoly_C_mul]
  suffices h : differencePoly (_root_.Polynomial.X ^ p ^ i : R[X]) ε = 0 by rw [h, mul_zero]
  rw [differencePoly_def, pow_comp, X_comp, eval_pow, eval_X, add_pow_char_pow, map_pow]; ring

private lemma differencePoly_monomial_do (i j : ℕ) (a ε : R) :
    differencePoly (_root_.Polynomial.monomial (p ^ i + p ^ j) a) ε =
      C (a * ε ^ p ^ j) * _root_.Polynomial.X ^ p ^ i +
        C (a * ε ^ p ^ i) * _root_.Polynomial.X ^ p ^ j := by
  rw [← C_mul_X_pow_eq_monomial, differencePoly_C_mul, differencePoly_def, pow_comp, X_comp,
    eval_pow, eval_X, pow_add, pow_add, pow_add, add_pow_char_pow, add_pow_char_pow,
    map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
  ring

/-- Over a commutative ring of prime characteristic $p$, every difference polynomial
$\Delta_f(X, \varepsilon)$ of a Dembowski–Ostrom polynomial $f$ is $p$-linearized. -/
theorem IsDembowskiOstrom.isQLinearized_differencePoly
    {f : R[X]} (hf : IsDembowskiOstrom p f) (ε : R) :
    _root_.Polynomial.IsQLinearized p (differencePoly f ε) := by
  nth_rw 1 [f.as_sum_support]
  rw [differencePoly_sum]
  refine isQLinearized_sum f.support fun n hn ↦ ?_
  rcases hf n (_root_.Polynomial.mem_support_iff.mp hn) with ⟨i, j, rfl⟩
  rw [differencePoly_monomial_do (p := p)]
  exact (_root_.Polynomial.IsQLinearized.C_mul_X_pow p i _).add
    (_root_.Polynomial.IsQLinearized.C_mul_X_pow p j _)

/-- For a Dembowski–Ostrom polynomial in prime characteristic $p$, the difference map
$x \mapsto \Delta_f(x, \varepsilon)$ is additive. -/
theorem IsDembowskiOstrom.eval_differencePoly_add
    {f : R[X]} (hf : IsDembowskiOstrom p f) (ε x y : R) :
    (differencePoly f ε).eval (x + y) =
      (differencePoly f ε).eval x + (differencePoly f ε).eval y :=
  IsQLinearized.eval_add_of_charP (hf.isQLinearized_differencePoly ε) x y

/-- For a Dembowski–Ostrom polynomial in prime characteristic $p$, the difference map
$x \mapsto \Delta_f(x, \varepsilon)$ preserves subtraction. -/
theorem IsDembowskiOstrom.eval_differencePoly_sub
    {f : R[X]} (hf : IsDembowskiOstrom p f) (ε x y : R) :
    (differencePoly f ε).eval (x - y) =
      (differencePoly f ε).eval x - (differencePoly f ε).eval y :=
  IsQLinearized.eval_sub_of_charP (hf.isQLinearized_differencePoly ε) x y

private lemma two_pow_char_pow (i : ℕ) : (2 : R) ^ p ^ i = 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih]
    simpa [one_add_one_eq_two] using add_pow_char (1 : R) 1 p

/-- For a Dembowski–Ostrom polynomial in prime characteristic $p$, scaling the input by $2$
multiplies the value by $4$: $f(2x) = 4 f(x)$. -/
theorem IsDembowskiOstrom.eval_two_mul
    {f : R[X]} (hf : IsDembowskiOstrom p f) (x : R) :
    f.eval (2 * x) = 4 * f.eval x := by
  simp only [eval_eq_sum, _root_.Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rcases hf n (_root_.Polynomial.mem_support_iff.mp hn) with ⟨i, j, rfl⟩
  rw [mul_pow, pow_add (2 : R), two_pow_char_pow (p := p) i, two_pow_char_pow (p := p) j]; ring

/-- For a Dembowski–Ostrom polynomial in prime characteristic $p$, the diagonal difference
satisfies $\Delta_f(x, x) = 2 f(x)$. -/
theorem IsDembowskiOstrom.eval_differencePoly_self
    {f : R[X]} (hf : IsDembowskiOstrom p f) (x : R) :
    (differencePoly f x).eval x = 2 * f.eval x := by
  rw [eval_differencePoly, ← two_mul, hf.eval_two_mul]; ring

/-- Polarization identity for Dembowski–Ostrom polynomials in prime characteristic $p$:
$\Delta_f(x + y, x - y) = 2 (f(x) - f(y))$. -/
theorem IsDembowskiOstrom.eval_differencePoly_add_sub
    {f : R[X]} (hf : IsDembowskiOstrom p f) (x y : R) :
    (differencePoly f (x - y)).eval (x + y) = 2 * (f.eval x - f.eval y) := by
  rw [hf.eval_differencePoly_add, eval_differencePoly_symm f x (x - y),
    eval_differencePoly_symm f y (x - y), hf.eval_differencePoly_sub,
    hf.eval_differencePoly_sub, hf.eval_differencePoly_self, hf.eval_differencePoly_self,
    eval_differencePoly_symm f x y]
  ring

end CharP

end CommRing

/-! ### 2. Linearized Polynomial Permutation Criterion -/

section LinearizedPermutation

variable {K : Type*} [CommRing K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Linearized polynomial permutation criterion**: over a finite commutative ring of prime
characteristic $p$, a $p$-linearized polynomial $L \in K[X]$ is a permutation polynomial if and
only if $0$ is its only root in $K$. -/
theorem IsQLinearized.isPermutation_iff_eq_zero_of_eval_eq_zero
    {L : K[X]} (hL : _root_.Polynomial.IsQLinearized p L) :
    L.IsPermutation ↔ ∀ x : K, L.eval x = 0 → x = 0 := by
  let φ : K →+ K :=
    { toFun := fun x ↦ L.eval x
      map_zero' := hL.eval_zero (Fact.out : p.Prime).one_lt
      map_add' := IsQLinearized.eval_add_of_charP hL }
  rw [isPermutation_iff_injective]
  exact injective_iff_map_eq_zero φ

end LinearizedPermutation

/-! ### 3. Planar Polynomials and Equivalence Invariance -/

section Planar

variable {R : Type*} [CommRing R]

/-- Normalized-difference characterization of `PaperLib.Polynomial.IsPlanar`: a polynomial
$f \in R[X]$ is planar if and only if every nonzero difference polynomial
$\Delta_f(X, \varepsilon) = f(X + \varepsilon) - f(X) - f(\varepsilon)$ is a permutation
polynomial of $R$. -/
theorem isPlanar_iff_differencePoly {f : R[X]} :
    IsPlanar f ↔ ∀ ε : R, ε ≠ 0 → (differencePoly f ε).IsPermutation := by
  simpa [differencePoly_def] using isPlanar_iff_sub_eval (f := f)

/-- Bijectivity characterization of `PaperLib.Polynomial.IsPlanar` via normalized differences. -/
theorem isPlanar_iff_bijective {f : R[X]} :
    IsPlanar f ↔ ∀ ε : R, ε ≠ 0 →
      _root_.Function.Bijective (fun x : R ↦ f.eval (x + ε) - f.eval x - f.eval ε) := by
  simp only [isPlanar_iff_differencePoly, isPermutation_iff, eval_differencePoly]

/-- Bijectivity characterization of `PaperLib.Polynomial.IsPlanar` via unnormalized differences
$x \mapsto f(x + \varepsilon) - f(x)$. -/
theorem isPlanar_iff_bijective_sub {f : R[X]} :
    IsPlanar f ↔ ∀ ε : R, ε ≠ 0 →
      _root_.Function.Bijective (fun x : R ↦ f.eval (x + ε) - f.eval x) := by
  rw [isPlanar_iff_bijective]
  refine forall₂_congr fun ε _ ↦ ?_
  have hcomp : (fun x : R ↦ f.eval (x + ε) - f.eval x - f.eval ε) =
      (Equiv.subRight (f.eval ε)) ∘ (fun x : R ↦ f.eval (x + ε) - f.eval x) := rfl
  rw [hcomp]
  exact (Equiv.subRight (f.eval ε)).bijective.of_comp_iff' _

/-- Left multiplication by a unit constant preserves planarity. -/
theorem isPlanar_C_mul_iff_of_isUnit {a : R} (ha : IsUnit a) (f : R[X]) :
    IsPlanar (C a * f) ↔ IsPlanar f :=
  isPlanar_C_mul_of_isUnit_iff ha

/-- Precomposition with an invertible affine polynomial $a X + b$ ($a \in R^\times$) preserves
planarity. -/
theorem isPlanar_comp_affine_iff_of_isUnit {a : R} (ha : IsUnit a) (b : R) (f : R[X]) :
    IsPlanar (f.comp (C a * X + C b)) ↔ IsPlanar f := by
  rw [isPlanar_iff_bijective_sub, isPlanar_iff_bijective_sub]
  rcases ha with ⟨u, rfl⟩
  let eMul : R ≃ R :=
    ⟨fun x ↦ (u : R) * x, fun x ↦ ((u⁻¹ : Rˣ) : R) * x, fun x ↦ by simp, fun x ↦ by simp⟩
  let eAff : R ≃ R :=
    ⟨fun x ↦ (u : R) * x + b, fun x ↦ ((u⁻¹ : Rˣ) : R) * (x - b),
      fun x ↦ by simp, fun x ↦ by simp only [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]⟩
  have hfun (ε : R) :
      (fun x : R ↦ (f.comp (C (u : R) * X + C b)).eval (x + ε) -
        (f.comp (C (u : R) * X + C b)).eval x) =
      (fun z : R ↦ f.eval (z + eMul ε) - f.eval z) ∘ eAff := by
    funext x
    simp only [_root_.Function.comp_apply, eval_comp, eval_add, eval_mul, eval_C, eval_X,
      eAff, eMul, Equiv.coe_fn_mk]
    have hring : (u : R) * (x + ε) + b = (u : R) * x + b + (u : R) * ε := by ring
    rw [hring]
  constructor
  · intro h δ hδ
    have hε : eMul.symm δ ≠ 0 := fun h0 ↦ hδ (by simpa [eMul] using congrArg eMul h0)
    have hbij := h (eMul.symm δ) hε
    rw [hfun, Equiv.apply_symm_apply] at hbij
    exact (eAff.bijective.of_comp_iff _).mp hbij
  · intro h ε hε
    have hδ : eMul ε ≠ 0 := fun h0 ↦ hε (by simpa [eMul] using congrArg eMul.symm h0)
    rw [hfun]
    exact (h (eMul ε) hδ).comp eAff.bijective

/-- Transporting coefficients along a ring isomorphism preserves planarity. -/
theorem isPlanar_map_iff_of_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S) {f : R[X]} :
    IsPlanar (f.map (e : R →+* S)) ↔ IsPlanar f := by
  simp only [isPlanar_iff_differencePoly]
  constructor
  · intro h ε hε
    have hε' : (e : R →+* S) ε ≠ 0 := fun h0 ↦ hε (e.injective (by simpa using h0))
    have hp := h ((e : R →+* S) ε) hε'
    rw [differencePoly_map] at hp
    exact (isPermutation_map_iff_of_ringEquiv e).mp hp
  · intro h δ hδ
    have hε : e.symm δ ≠ 0 := fun h0 ↦ hδ (e.symm.injective (by simpa using h0))
    have hp := (isPermutation_map_iff_of_ringEquiv e).mpr (h (e.symm δ) hε)
    rw [← differencePoly_map] at hp
    have heq : (e : R →+* S) (e.symm δ) = δ := e.apply_symm_apply δ
    rwa [heq] at hp

/-- No polynomial over a nontrivial commutative ring of characteristic $2$ is planar. -/
theorem IsPlanar.not_char_two [Nontrivial R] {f : R[X]} (hf : IsPlanar f) : ¬ CharP R 2 := by
  intro hchar
  have h2 : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  have h11 : (1 : R) + 1 = 0 := by rwa [one_add_one_eq_two]
  have hneg (a : R) : -a = a := neg_eq_of_add_eq_zero_left <| by
    calc a + a = (1 + 1) * a := by ring
      _ = 0 := by rw [h11, zero_mul]
  have hbij := (isPlanar_iff_bijective.mp hf) 1 one_ne_zero
  have heq : f.eval (0 + 1) - f.eval 0 - f.eval 1 =
      f.eval (1 + 1) - f.eval 1 - f.eval 1 := by
    rw [zero_add, h11]
    calc f.eval 1 - f.eval 0 - f.eval 1 = -f.eval 0 := by ring
      _ = f.eval 0 := hneg _
      _ = f.eval 0 - 2 * f.eval 1 := by rw [h2, zero_mul, sub_zero]
      _ = f.eval 0 - f.eval 1 - f.eval 1 := by ring
  exact zero_ne_one (hbij.1 heq)

/-- Constant polynomials over a nontrivial commutative ring are never planar. -/
theorem not_isPlanar_C [Nontrivial R] (c : R) : ¬ IsPlanar (C c : R[X]) := by
  intro h
  have hp := (isPlanar_iff_differencePoly.mp h) 1 one_ne_zero
  rw [differencePoly_C, ← map_neg] at hp
  exact not_isPermutation_C (-c) hp

/-- Adding a $p$-linearized polynomial preserves planarity in prime characteristic $p$. -/
theorem IsQLinearized.isPlanar_add_iff {p : ℕ} [Fact p.Prime] [CharP R p]
    {L : R[X]} (hL : _root_.Polynomial.IsQLinearized p L) (f : R[X]) :
    IsPlanar (f + L) ↔ IsPlanar f := by
  simp only [isPlanar_iff_differencePoly, differencePoly_add,
    IsQLinearized.differencePoly_eq_zero hL, add_zero]

end Planar

section PlanarField

variable {K : Type*} [Field K]

/-- Left multiplication by a nonzero scalar preserves planarity over a field. -/
theorem isPlanar_C_mul_iff {a : K} (ha : a ≠ 0) (f : K[X]) :
    IsPlanar (C a * f) ↔ IsPlanar f :=
  isPlanar_C_mul_iff_of_isUnit ha.isUnit f

/-- Precomposition with an invertible affine polynomial $a X + b$ ($a \neq 0$) preserves
planarity over a field. -/
theorem isPlanar_comp_affine_iff {a : K} (ha : a ≠ 0) (b : K) (f : K[X]) :
    IsPlanar (f.comp (C a * X + C b)) ↔ IsPlanar f :=
  isPlanar_comp_affine_iff_of_isUnit ha.isUnit b f

end PlanarField

/-! ### 4. Weng–Zeng and Coulter–Matthews Planarity Theorems -/

section CompositionAndWengZeng

/-- **Coulter–Matthews composition theorem**: over a finite commutative ring of prime
characteristic $p$, if $L \in K[X]$ is $p$-linearized and $g \in K[X]$ is arbitrary, then
$L \circ g$ is planar if and only if $L$ is a permutation polynomial and $g$ is planar. -/
theorem IsQLinearized.isPlanar_comp_iff
    {K : Type*} [CommRing K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {L : K[X]} (hL : _root_.Polynomial.IsQLinearized p L) (g : K[X]) :
    IsPlanar (L.comp g) ↔ L.IsPermutation ∧ IsPlanar g := by
  have hcomp (ε : K) :
      (fun x : K ↦ (differencePoly (L.comp g) ε).eval x) =
      (fun y : K ↦ L.eval y) ∘ (fun x : K ↦ (differencePoly g ε).eval x) := by
    funext x
    simp only [_root_.Function.comp_apply, eval_differencePoly, eval_comp,
      IsQLinearized.eval_sub_of_charP hL]
  rw [isPlanar_iff_differencePoly, isPlanar_iff_differencePoly]
  constructor
  · intro hLg
    have hLperm : L.IsPermutation := by
      rcases subsingleton_or_nontrivial K with hsub | hnt
      · rw [isPermutation_iff]
        exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩
      · have hbij := isPermutation_iff.mp (hLg 1 one_ne_zero)
        rw [hcomp 1] at hbij
        exact isPermutation_iff_surjective.mpr hbij.2.of_comp
    refine ⟨hLperm, fun ε hε ↦ ?_⟩
    have hbij := isPermutation_iff.mp (hLg ε hε)
    rw [hcomp ε] at hbij
    exact isPermutation_iff_injective.mpr hbij.1.of_comp
  · rintro ⟨hLperm, hg⟩ ε hε
    rw [isPermutation_iff, hcomp ε]
    exact (isPermutation_iff.mp hLperm).comp (isPermutation_iff.mp (hg ε hε))

/-- Over a finite field of prime characteristic $p$, precomposing any polynomial with the
iterated Frobenius monomial $X^{p^n}$ preserves planarity. -/
theorem isPlanar_comp_X_pow_prime_pow_iff
    {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (f : K[X]) (n : ℕ) :
    IsPlanar (f.comp (X ^ p ^ n)) ↔ IsPlanar f := by
  let φ : K →+* K := _root_.iterateFrobenius K p n
  have hφ_apply (x : K) : φ x = x ^ p ^ n := by
    simp [φ, _root_.iterateFrobenius_def]
  let e : K ≃ K := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.injective)
  rw [isPlanar_iff_bijective_sub, isPlanar_iff_bijective_sub]
  have hfun (ε : K) :
      (fun x : K ↦ (f.comp (X ^ p ^ n)).eval (x + ε) - (f.comp (X ^ p ^ n)).eval x) =
      (fun z : K ↦ f.eval (z + e ε) - f.eval z) ∘ e := by
    funext x
    simp only [_root_.Function.comp_apply, eval_comp, eval_pow, eval_X, add_pow_char_pow,
      e, Equiv.ofBijective_apply, hφ_apply]
  constructor
  · intro h δ hδ
    have hε : e.symm δ ≠ 0 := fun h0 ↦ hδ <| by
      have h1 : e (e.symm δ) = e 0 := congrArg e h0
      rw [Equiv.apply_symm_apply] at h1
      simpa [e] using h1
    have hbij := h (e.symm δ) hε
    rw [hfun, Equiv.apply_symm_apply] at hbij
    exact (e.bijective.of_comp_iff _).mp hbij
  · intro h ε hε
    have hδ : e ε ≠ 0 := fun h0 ↦ hε (φ.injective (by simpa [e] using h0))
    rw [hfun]
    exact (h (e ε) hδ).comp e.bijective

/-- Over a finite commutative ring of prime characteristic $p$, a Dembowski–Ostrom polynomial
is planar if and only if $f(x + y) - f(x) - f(y) \neq 0$ for all nonzero $x, y$. -/
theorem IsDembowskiOstrom.isPlanar_iff_forall_difference_ne_zero
    {K : Type*} [CommRing K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {f : K[X]} (hf : IsDembowskiOstrom p f) :
    IsPlanar f ↔ ∀ x y : K, x ≠ 0 → y ≠ 0 → f.eval (x + y) - f.eval x - f.eval y ≠ 0 := by
  rw [isPlanar_iff_differencePoly]
  constructor
  · intro h x y hx hy h0
    have hperm := (IsQLinearized.isPermutation_iff_eq_zero_of_eval_eq_zero
      (hf.isQLinearized_differencePoly y)).mp (h y hy)
    exact hx (hperm x (by simpa [eval_differencePoly] using h0))
  · intro h ε hε
    rw [IsQLinearized.isPermutation_iff_eq_zero_of_eval_eq_zero
      (hf.isQLinearized_differencePoly ε)]
    intro x hx
    by_contra hx0
    exact h x ε hx0 hε (by simpa [eval_differencePoly] using hx)

private lemma two_ne_zero_of_charP_ne_two {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)

private lemma ne_neg_of_ne_zero {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) {x : K} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have h2x : (2 : K) * x = 0 := by
    calc (2 : K) * x = x + x := two_mul x
      _ = -x + x := by nth_rw 1 [h]
      _ = 0 := neg_add_cancel x
  exact hx ((mul_eq_zero.mp h2x).resolve_left (two_ne_zero_of_charP_ne_two (p := p) hp2))

/-- Over a finite field of odd prime characteristic $p$, a Dembowski–Ostrom polynomial $f$ is
planar if and only if $f(x) = f(y) \iff x = y \lor x = -y$ for all $x, y \in K$. -/
theorem IsDembowskiOstrom.isPlanar_iff_eval_eq_iff
    {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    {f : K[X]} (hf : IsDembowskiOstrom p f) :
    IsPlanar f ↔ ∀ x y : K, f.eval x = f.eval y ↔ x = y ∨ x = -y := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP_ne_two (p := p) hp2
  rw [hf.isPlanar_iff_forall_difference_ne_zero]
  constructor
  · intro h x y
    constructor
    · intro hxy
      by_contra hne
      push Not at hne
      have hdiff := hf.eval_differencePoly_add_sub x y
      rw [hxy, sub_self, mul_zero, eval_differencePoly] at hdiff
      exact h (x + y) (x - y) (fun h0 ↦ hne.2 (eq_neg_of_add_eq_zero_left h0))
        (sub_ne_zero.mpr hne.1) hdiff
    · rintro (rfl | rfl)
      · rfl
      · exact hf.eval_neg hodd y
  · intro h u v hu hv h0
    let x : K := (2 : K)⁻¹ * (u + v)
    let y : K := (2 : K)⁻¹ * (u - v)
    have hxy_add : x + y = u := by dsimp [x, y]; field_simp [h2]; ring
    have hxy_sub : x - y = v := by dsimp [x, y]; field_simp [h2]; ring
    have hpol : 2 * (f.eval x - f.eval y) = 0 := by
      rw [← hf.eval_differencePoly_add_sub x y, hxy_add, hxy_sub, eval_differencePoly]
      exact h0
    have hfeq : f.eval x = f.eval y := sub_eq_zero.mp ((mul_eq_zero.mp hpol).resolve_left h2)
    rcases (h x y).mp hfeq with heq | heq
    · exact hv (by rw [← hxy_sub, heq, sub_self])
    · exact hu (by rw [← hxy_add, heq, neg_add_cancel])

/-- Over a finite field of odd characteristic, a Dembowski–Ostrom polynomial with a nonzero root
cannot be planar. -/
theorem IsDembowskiOstrom.not_isPlanar_of_eval_eq_zero
    {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    {f : K[X]} (hf : IsDembowskiOstrom p f) {z : K} (hz : z ≠ 0) (h0 : f.eval z = 0) :
    ¬ IsPlanar f := by
  intro hpl
  have hfz : f.eval z = f.eval 0 := by rw [h0, hf.eval_zero (Fact.out : p.Prime).pos]
  rcases ((hf.isPlanar_iff_eval_eq_iff hp2).mp hpl z 0).mp hfz with rfl | hneg
  · exact hz rfl
  · exact hz (by simpa using hneg)

private lemma odd_card_of_charP_ne_two {K : Type*} [Field K] [Fintype K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) : Odd (Fintype.card K) := by
  rcases _root_.FiniteField.card K p with ⟨n, hn⟩
  rw [hn.2]
  exact ((Fact.out : p.Prime).odd_of_ne_two hp2).pow

private lemma pair_subset_fiber_erase_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {f : K[X]} (hf : IsDembowskiOstrom p f)
    {x : K} (hx : x ≠ 0) :
    ({x, -x} : Finset K) ⊆ {z ∈ Finset.univ.erase (0 : K) | f.eval z = f.eval x} := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  rcases hz with rfl | rfl
  · exact ⟨hx, rfl⟩
  · exact ⟨neg_ne_zero.mpr hx, hf.eval_neg hodd x⟩

section WengZengCard

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {p : ℕ} [Fact p.Prime] [CharP K p]

private lemma two_le_card_fiber_erase_zero (hp2 : p ≠ 2)
    {f : K[X]} (hf : IsDembowskiOstrom p f)
    {y : K} (hy : y ∈ Finset.image (fun x : K ↦ f.eval x) (Finset.univ.erase 0)) :
    2 ≤ ({x ∈ Finset.univ.erase (0 : K) | f.eval x = y}).card := by
  rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
  have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxS).1
  calc 2 = ({x, -x} : Finset K).card := (Finset.card_pair (ne_neg_of_ne_zero (p := p) hp2 hx0)).symm
    _ ≤ _ := Finset.card_le_card (pair_subset_fiber_erase_zero hp2 hf hx0)

/-- For any Dembowski–Ostrom polynomial over a finite field of odd characteristic, the image of
$K \setminus \{0\}$ has cardinality at most $(|K| - 1) / 2$. -/
theorem IsDembowskiOstrom.card_image_erase_zero_le (hp2 : p ≠ 2)
    {f : K[X]} (hf : IsDembowskiOstrom p f) :
    (Finset.image (fun x : K ↦ f.eval x) (Finset.univ.erase 0)).card ≤
      (Fintype.card K - 1) / 2 := by
  let S : Finset K := Finset.univ.erase 0
  let I₀ : Finset K := S.image (fun x : K ↦ f.eval x)
  have hsum : ∑ y ∈ I₀, ({x ∈ S | f.eval x = y}).card = S.card :=
    (Finset.sum_card_fiberwise_eq_card_filter S I₀ (fun x ↦ f.eval x)).trans (by
      rw [Finset.filter_true_of_mem]; intro x hx; exact Finset.mem_image_of_mem _ hx)
  have hle : 2 * I₀.card ≤ S.card := by
    calc 2 * I₀.card = ∑ _y ∈ I₀, 2 := by simp [mul_comm]
      _ ≤ ∑ y ∈ I₀, ({x ∈ S | f.eval x = y}).card :=
        Finset.sum_le_sum fun y hy ↦ two_le_card_fiber_erase_zero hp2 hf hy
      _ = S.card := hsum
  have hScard : S.card = Fintype.card K - 1 := by simp [S]
  change I₀.card ≤ (Fintype.card K - 1) / 2
  omega

/-- For any Dembowski–Ostrom polynomial over a finite field of odd characteristic, the image of
$K$ has cardinality at most $(|K| + 1) / 2$. -/
theorem IsDembowskiOstrom.card_image_univ_le (hp2 : p ≠ 2)
    {f : K[X]} (hf : IsDembowskiOstrom p f) :
    (Finset.univ.image (fun x : K ↦ f.eval x)).card ≤ (Fintype.card K + 1) / 2 := by
  have huniv : (Finset.univ : Finset K) = insert 0 (Finset.univ.erase 0) :=
    (Finset.insert_erase (Finset.mem_univ (0 : K))).symm
  have himg : Finset.univ.image (fun x : K ↦ f.eval x) =
      insert 0 ((Finset.univ.erase 0).image (fun x : K ↦ f.eval x)) := by
    conv_lhs => rw [huniv]
    rw [Finset.image_insert, hf.eval_zero (Fact.out : p.Prime).pos]
  rw [himg]
  have h1 := Finset.card_insert_le 0 ((Finset.univ.erase 0).image (fun x : K ↦ f.eval x))
  have h2 := hf.card_image_erase_zero_le hp2
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
  omega

/-- **Weng–Zeng punctured-image criterion**: over a finite field of odd characteristic, a
Dembowski–Ostrom polynomial $f$ is planar if and only if $f(K \setminus \{0\})$ has cardinality
$(|K| - 1) / 2$ and $f$ has no nonzero root in $K$. -/
theorem IsDembowskiOstrom.isPlanar_iff_card_image_erase_zero_and_no_nonzero_root (hp2 : p ≠ 2)
    {f : K[X]} (hf : IsDembowskiOstrom p f) :
    IsPlanar f ↔
      (Finset.image (fun x : K ↦ f.eval x) (Finset.univ.erase 0)).card = (Fintype.card K - 1) / 2 ∧
      ∀ x : K, x ≠ 0 → f.eval x ≠ 0 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hoddK : Odd (Fintype.card K) := odd_card_of_charP_ne_two (K := K) (p := p) hp2
  let S : Finset K := Finset.univ.erase 0
  let I₀ : Finset K := S.image (fun x : K ↦ f.eval x)
  have hScard : S.card = Fintype.card K - 1 := by simp [S]
  have hsum : ∑ y ∈ I₀, ({x ∈ S | f.eval x = y}).card = S.card :=
    (Finset.sum_card_fiberwise_eq_card_filter S I₀ (fun x ↦ f.eval x)).trans (by
      rw [Finset.filter_true_of_mem]; intro x hx; exact Finset.mem_image_of_mem _ hx)
  rw [hf.isPlanar_iff_eval_eq_iff hp2]
  constructor
  · intro h
    refine ⟨?_, fun x hx hfx ↦ ?_⟩
    · have hfib : ∀ y ∈ I₀, ({x ∈ S | f.eval x = y}).card = 2 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxS).1
        have hset : {z ∈ S | f.eval z = f.eval x} = {x, -x} := by
          refine Finset.Subset.antisymm ?_ (pair_subset_fiber_erase_zero hp2 hf hx0)
          intro z hz
          simp only [Finset.mem_filter] at hz
          simpa [Finset.mem_insert, Finset.mem_singleton] using (h z x).mp hz.2
        rw [hset, Finset.card_pair (ne_neg_of_ne_zero (p := p) hp2 hx0)]
      have h2mul : 2 * I₀.card = Fintype.card K - 1 := by
        calc 2 * I₀.card = ∑ _y ∈ I₀, 2 := by simp [mul_comm]
          _ = ∑ y ∈ I₀, ({x ∈ S | f.eval x = y}).card :=
            Finset.sum_congr rfl fun y hy ↦ (hfib y hy).symm
          _ = Fintype.card K - 1 := hsum.trans hScard
      change I₀.card = (Fintype.card K - 1) / 2
      omega
    · have hfz : f.eval x = f.eval 0 := by rw [hfx, hf.eval_zero (Fact.out : p.Prime).pos]
      rcases (h x 0).mp hfz with rfl | hneg
      · exact hx rfl
      · exact hx (by simpa using hneg)
  · rintro ⟨hcard, hnz⟩
    have h2mul : 2 * I₀.card = S.card := by
      rcases hoddK with ⟨m, hm⟩
      change I₀.card = (Fintype.card K - 1) / 2 at hcard
      rw [hScard, hcard, hm]
      omega
    have hsum_eq : ∑ _y ∈ I₀, 2 = ∑ y ∈ I₀, ({x ∈ S | f.eval x = y}).card := by
      rw [hsum, ← h2mul]; simp [mul_comm]
    have hfib : ∀ y ∈ I₀, ({x ∈ S | f.eval x = y}).card = 2 := fun y hy ↦
      ((Finset.sum_eq_sum_iff_of_le
        (fun z hz ↦ two_le_card_fiber_erase_zero hp2 hf hz)).mp hsum_eq y hy).symm
    intro x y
    constructor
    · intro hxy
      by_cases hx : x = 0
      · subst hx
        by_cases hy : y = 0
        · exact Or.inl hy.symm
        · exact False.elim (hnz y hy (by rw [← hxy, hf.eval_zero (Fact.out : p.Prime).pos]))
      · by_cases hy : y = 0
        · subst hy
          exact False.elim (hnz x hx (by rw [hxy, hf.eval_zero (Fact.out : p.Prime).pos]))
        · have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
          have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
          have heqset : ({y, -y} : Finset K) = {z ∈ S | f.eval z = f.eval y} :=
            Finset.eq_of_subset_of_card_le (pair_subset_fiber_erase_zero hp2 hf hy)
              (by rw [hfib _ (Finset.mem_image_of_mem _ hyS),
                Finset.card_pair (ne_neg_of_ne_zero (p := p) hp2 hy)])
          have hxmem : x ∈ ({y, -y} : Finset K) := by
            rw [heqset]; exact Finset.mem_filter.mpr ⟨hxS, hxy⟩
          simpa [Finset.mem_insert, Finset.mem_singleton] using hxmem
    · rintro (rfl | rfl)
      · rfl
      · exact hf.eval_neg hodd y

/-- **Weng–Zeng image-cardinality criterion**: over a finite field of odd characteristic, a
Dembowski–Ostrom polynomial $f$ is planar if and only if its image $f(K)$ has cardinality
$(|K| + 1) / 2$. -/
theorem IsDembowskiOstrom.isPlanar_iff_card_image_univ (hp2 : p ≠ 2)
    {f : K[X]} (hf : IsDembowskiOstrom p f) :
    IsPlanar f ↔ (Finset.univ.image (fun x : K ↦ f.eval x)).card = (Fintype.card K + 1) / 2 := by
  have hoddK : Odd (Fintype.card K) := odd_card_of_charP_ne_two (K := K) (p := p) hp2
  let I₀ : Finset K := (Finset.univ.erase 0).image (fun x : K ↦ f.eval x)
  have huniv : (Finset.univ : Finset K) = insert 0 (Finset.univ.erase 0) :=
    (Finset.insert_erase (Finset.mem_univ (0 : K))).symm
  have himg : Finset.univ.image (fun x : K ↦ f.eval x) = insert 0 I₀ := by
    conv_lhs => rw [huniv]
    rw [Finset.image_insert, hf.eval_zero (Fact.out : p.Prime).pos]
  have hle : I₀.card ≤ (Fintype.card K - 1) / 2 := hf.card_image_erase_zero_le hp2
  have h0_iff : (0 : K) ∉ I₀ ↔ ∀ x : K, x ≠ 0 → f.eval x ≠ 0 := by simp [I₀, Finset.mem_image]
  rw [hf.isPlanar_iff_card_image_erase_zero_and_no_nonzero_root hp2, himg, ← h0_iff]
  change I₀.card = (Fintype.card K - 1) / 2 ∧ (0 : K) ∉ I₀ ↔
    (insert 0 I₀).card = (Fintype.card K + 1) / 2
  rcases hoddK with ⟨m, hm⟩
  constructor
  · rintro ⟨hcard, h0⟩
    rw [Finset.card_insert_of_notMem h0, hcard, hm]; omega
  · intro hcard
    by_cases h0 : (0 : K) ∈ I₀
    · rw [Finset.insert_eq_of_mem h0] at hcard; omega
    · rw [Finset.card_insert_of_notMem h0] at hcard; exact ⟨by omega, h0⟩

/-- If the image of $K \setminus \{0\}$ under a Dembowski–Ostrom polynomial has cardinality
strictly less than $(|K| - 1) / 2$, then the polynomial is not planar. -/
theorem IsDembowskiOstrom.not_isPlanar_of_card_image_erase_zero_lt (hp2 : p ≠ 2)
    {f : K[X]} (hf : IsDembowskiOstrom p f)
    (hlt : (Finset.image (fun x : K ↦ f.eval x) (Finset.univ.erase 0)).card <
      (Fintype.card K - 1) / 2) :
    ¬ IsPlanar f := by
  intro hpl
  have heq := ((hf.isPlanar_iff_card_image_erase_zero_and_no_nonzero_root hp2).mp hpl).1
  omega

end WengZengCard

end CompositionAndWengZeng

end Polynomial

/-! ### 5. Coulter–Matthews Classification of Planar Dembowski–Ostrom Monomials -/

namespace FiniteField

open _root_.FiniteField

private lemma gcd_pow_sub_one (p : ℕ) (hp : 0 < p) :
    ∀ a b : ℕ, Nat.gcd (p ^ a - 1) (p ^ b - 1) = p ^ Nat.gcd a b - 1 := by
  intro a b
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ s ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rcases le_total a b with hab | hba
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
          have hpow : p ^ (a + c) - 1 = p ^ c * (p ^ a - 1) + (p ^ c - 1) := by
            zify [Nat.one_le_pow a p hp, Nat.one_le_pow c p hp, Nat.one_le_pow (a + c) p hp]
            rw [pow_add]; ring
          rw [hpow, mul_comm (p ^ c), Nat.gcd_mul_left_add_right, add_comm a c,
            Nat.gcd_add_self_right]
          exact ih (a + c) (by omega) a c rfl
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hba
          rw [Nat.gcd_comm, Nat.gcd_comm (b + c)]
          have hpow : p ^ (b + c) - 1 = p ^ c * (p ^ b - 1) + (p ^ c - 1) := by
            zify [Nat.one_le_pow b p hp, Nat.one_le_pow c p hp, Nat.one_le_pow (b + c) p hp]
            rw [pow_add]; ring
          rw [hpow, mul_comm (p ^ c), Nat.gcd_mul_left_add_right, add_comm b c,
            Nat.gcd_add_self_right]
          exact ih (b + c) (by omega) b c rfl

private lemma not_gcd_pow_sub_one_dvd_half_iff_odd
    {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) (α : ℕ) :
    ¬ Nat.gcd (p ^ α - 1) (p ^ e - 1) ∣ (p ^ e - 1) / 2 ↔ Odd (e / Nat.gcd α e) := by
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  let g := Nat.gcd α e
  let k := e / g
  have hg_dvd : g ∣ e := Nat.gcd_dvd_right α e
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd he
  have he_eq : e = g * k := (Nat.mul_div_cancel' hg_dvd).symm
  let q := p ^ g
  have hq_odd : Odd q := hodd_p.pow
  have hq_ge : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hg_pos.ne' p)
  have hd_pos : 0 < q - 1 := by omega
  have hN_even : Even (p ^ e - 1) := by
    rcases hodd_p.pow (n := e) with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hgeom : p ^ e - 1 = (q - 1) * ∑ i ∈ Finset.range k, q ^ i := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow e p hp.pos]
    rw [he_eq, pow_mul]
    have hg' := geom_sum_mul (q : ℤ) k
    have hqcast : ((p : ℤ) ^ g) = (q : ℤ) := by simp [q]
    rw [hqcast]; linarith
  have hdvd_iff : Nat.gcd (p ^ α - 1) (p ^ e - 1) ∣ (p ^ e - 1) / 2 ↔
      2 ∣ ∑ i ∈ Finset.range k, q ^ i := by
    rw [gcd_pow_sub_one p hp.pos α e]
    change (q - 1) ∣ (p ^ e - 1) / 2 ↔ 2 ∣ ∑ i ∈ Finset.range k, q ^ i
    have htwo : (q - 1) ∣ (p ^ e - 1) / 2 ↔ 2 * (q - 1) ∣ p ^ e - 1 := by
      rcases hN_even with ⟨m, hm⟩
      have hhalf : (p ^ e - 1) / 2 = m := by omega
      rw [hhalf, hm, ← two_mul]
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).symm
    rw [htwo, hgeom, mul_comm 2 (q - 1), mul_dvd_mul_iff_left hd_pos.ne']
  have hpar : (∑ i ∈ Finset.range k, q ^ i) % 2 = k % 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp hq_odd.pow]; omega
  rw [hdvd_iff, Nat.dvd_iff_mod_eq_zero, hpar]
  change ¬ k % 2 = 0 ↔ Odd k
  rw [Nat.odd_iff]; omega

private lemma pos_of_card_eq_prime_pow {K : Type*} [Field K] [Fintype K] {p e : ℕ}
    (hcard : Fintype.card K = p ^ e) : 0 < e := by
  by_contra h0
  have he0 : e = 0 := by omega
  rw [he0, pow_zero] at hcard
  have := Fintype.one_lt_card (α := K)
  omega

private lemma charP_of_card_eq_prime_pow {K : Type*} [Field K] [Fintype K] {p e : ℕ}
    (hp : p.Prime) (hcard : Fintype.card K = p ^ e) : CharP K p := by
  have he : 0 < e := pos_of_card_eq_prime_pow hcard
  rcases _root_.FiniteField.card K (ringChar K) with ⟨n, hn⟩
  have hdvd : p ∣ ringChar K := hp.dvd_of_dvd_pow <| by
    rw [← hn.2, hcard]; exact dvd_pow_self p he.ne'
  rw [(Nat.prime_dvd_prime_iff_eq hp hn.1).mp hdvd]
  exact ringChar.charP K

private lemma exists_units_pow_eq_neg_one_iff
    {K : Type*} [Field K] [Fintype K] {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Fintype.card K = p ^ e) (m : ℕ) :
    (∃ z : Kˣ, z ^ m = -1) ↔ Nat.gcd m (p ^ e - 1) ∣ (p ^ e - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_card_eq_prime_pow hp hcard
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hneg1_ne_one : (-1 : Kˣ) ≠ 1 := fun h ↦ h2 <| by
    have hval : (-1 : K) = 1 := congrArg Units.val h
    calc (2 : K) = 1 + 1 := (one_add_one_eq_two).symm
      _ = (-1 : K) + 1 := by rw [hval]
      _ = 0 := neg_add_cancel 1
  let N : ℕ := p ^ e - 1
  have hcardU : Nat.card Kˣ = N := by rw [Nat.card_units K, Nat.card_eq_fintype_card, hcard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = N := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hN_pos : 0 < N := by rw [← hcardU]; exact Nat.card_pos
  have hgN : g ^ N = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hg_half : g ^ (N / 2) = -1 := by
    rcases Subgroup.mem_zpowers_iff.mp (hg (-1)) with ⟨k, hk⟩
    have hnn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (by omega)
    have hlt : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k (by omega)
    let r : ℕ := (k % (N : ℤ)).toNat
    have hr_lt : r < N := by omega
    have hr_eq : g ^ r = -1 := by
      have hk' : g ^ (k % (N : ℤ)) = g ^ k := by rw [← hord, zpow_mod_orderOf]
      rw [← hk, ← hk', ← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hr_eq
      exact hneg1_ne_one hr_eq.symm
    have hdvd : N ∣ 2 * r := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, hr_eq]; simp)
    rcases hdvd with ⟨t, ht⟩
    have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have ht_lt : t < 2 := by
      by_contra hge
      have h2t : 2 * N ≤ N * t := by nlinarith
      omega
    have ht1 : t = 1 := by omega
    have hr_half : r = N / 2 := by rw [ht1, mul_one] at ht; omega
    rwa [← hr_half]
  constructor
  · rintro ⟨z, hz⟩
    rcases Subgroup.mem_zpowers_iff.mp (hg z) with ⟨k, rfl⟩
    let r : ℕ := (k % (N : ℤ)).toNat
    have hgr : g ^ r = g ^ k := by
      have hnn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (by omega)
      have hk' : g ^ (k % (N : ℤ)) = g ^ k := by rw [← hord, zpow_mod_orderOf]
      rw [← hk', ← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hz' : g ^ (r * m) = g ^ (N / 2) := by rw [hg_half, ← hz, pow_mul, hgr]
    have hmodeq : r * m ≡ N / 2 [MOD N] := by
      have h1 : r * m ≡ N / 2 [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hz'
      rwa [hord] at h1
    exact (hmodeq.dvd_iff (Nat.gcd_dvd_right m N)).mp
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left m N) r)
  · rintro ⟨t, ht⟩
    let u : ℤ := Nat.gcdA m N * (t : ℤ)
    let v : ℤ := Nat.gcdB m N * (t : ℤ)
    have hbez : ((N / 2 : ℕ) : ℤ) = (m : ℤ) * u + (N : ℤ) * v := by
      have h2' : ((N / 2 : ℕ) : ℤ) = (Nat.gcd m N : ℤ) * (t : ℤ) := by exact_mod_cast ht
      rw [h2', Nat.gcd_eq_gcd_ab m N]; dsimp [u, v]; ring
    refine ⟨g ^ u, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm u (m : ℤ)]
    have hsub : (m : ℤ) * u = ((N / 2 : ℕ) : ℤ) + (N : ℤ) * (-v) := by linarith
    rw [hsub, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hgN, one_zpow, mul_one, hg_half]

/-- **Coulter–Matthews monomial planarity criterion**: over a finite field $K$ of cardinality
$p^e$ with $p$ an odd prime, the Dembowski–Ostrom monomial $X^{p^\alpha + 1}$ is planar if and
only if $e / \gcd(\alpha, e)$ is odd. -/
theorem isPlanar_X_pow_prime_pow_add_one_iff
    {K : Type*} [Field K] [Fintype K] {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Fintype.card K = p ^ e) (α : ℕ) :
    Polynomial.IsPlanar (X ^ (p ^ α + 1) : K[X]) ↔ Odd (e / Nat.gcd α e) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_card_eq_prime_pow hp hcard
  have he : 0 < e := pos_of_card_eq_prime_pow hcard
  have hdo : Polynomial.IsDembowskiOstrom p (X ^ (p ^ α + 1) : K[X]) := by
    simpa [pow_zero] using Polynomial.IsDembowskiOstrom.X_pow (R := K) p α 0
  rw [hdo.isPlanar_iff_forall_difference_ne_zero,
    ← not_gcd_pow_sub_one_dvd_half_iff_odd hp hp2 he α,
    ← exists_units_pow_eq_neg_one_iff hp hp2 hcard (p ^ α - 1)]
  have hdiff (x y : K) :
      (X ^ (p ^ α + 1) : K[X]).eval (x + y) - (X ^ (p ^ α + 1) : K[X]).eval x -
        (X ^ (p ^ α + 1) : K[X]).eval y =
      x ^ p ^ α * y + y ^ p ^ α * x := by
    rw [eval_pow, eval_X, eval_pow, eval_X, eval_pow, eval_X, pow_succ, pow_succ, pow_succ,
      add_pow_char_pow]
    ring
  constructor
  · rintro h ⟨z, hz⟩
    have hval : (z : K) ^ (p ^ α - 1) = -1 := congrArg Units.val hz
    have hpα : 1 ≤ p ^ α := Nat.one_le_pow α p hp.pos
    have hzpow : (z : K) ^ p ^ α = -(z : K) := by
      calc (z : K) ^ p ^ α = (z : K) ^ (p ^ α - 1 + 1) := by rw [Nat.sub_add_cancel hpα]
        _ = (z : K) ^ (p ^ α - 1) * (z : K) := pow_succ _ _
        _ = -(z : K) := by rw [hval, neg_one_mul]
    have hzero : (X ^ (p ^ α + 1) : K[X]).eval ((z : K) + 1) -
        (X ^ (p ^ α + 1) : K[X]).eval (z : K) - (X ^ (p ^ α + 1) : K[X]).eval 1 = 0 := by
      rw [hdiff, hzpow, one_pow, mul_one, one_mul, neg_add_cancel]
    exact h (z : K) 1 z.ne_zero one_ne_zero hzero
  · intro hne x y hx hy h0
    rw [hdiff] at h0
    let z : Kˣ := Units.mk0 (x * y⁻¹) (mul_ne_zero hx (inv_ne_zero hy))
    apply hne
    refine ⟨z, Units.ext ?_⟩
    have hpα : 1 ≤ p ^ α := Nat.one_le_pow α p hp.pos
    have hz_add : (z : K) ^ p ^ α + (z : K) = 0 := by
      have hmul : y ^ (p ^ α + 1) * ((z : K) ^ p ^ α + (z : K)) = 0 := by
        calc y ^ (p ^ α + 1) * ((z : K) ^ p ^ α + (z : K))
            = y ^ p ^ α * y * ((x * y⁻¹) ^ p ^ α + x * y⁻¹) := by simp [z, pow_succ]
          _ = x ^ p ^ α * y + y ^ p ^ α * x := by rw [mul_pow, inv_pow]; field_simp [hy]
          _ = 0 := h0
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hy)
    have hzpow : (z : K) ^ (p ^ α - 1) * (z : K) = (-1) * (z : K) := by
      rw [← pow_succ, Nat.sub_add_cancel hpα, neg_one_mul]
      exact eq_neg_of_add_eq_zero_left hz_add
    exact mul_right_cancel₀ z.ne_zero hzpow

/-- Over a finite field $K$ of cardinality $p^e$ with $p$ an odd prime, a nonzero scalar multiple
$b X^{p^\alpha + 1}$ is planar if and only if $e / \gcd(\alpha, e)$ is odd. -/
theorem isPlanar_C_mul_X_pow_add_one_iff
    {K : Type*} [Field K] [Fintype K] {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Fintype.card K = p ^ e)
    {b : K} (hb : b ≠ 0) (α : ℕ) :
    Polynomial.IsPlanar (C b * X ^ (p ^ α + 1) : K[X]) ↔ Odd (e / Nat.gcd α e) := by
  rw [Polynomial.isPlanar_C_mul_iff hb, isPlanar_X_pow_prime_pow_add_one_iff hp hp2 hcard α]

/-- Over a finite field $K$ of cardinality $p^e$ with $p$ an odd prime, a general nonzero
Dembowski–Ostrom monomial $b X^{p^n (p^\alpha + 1)}$ is planar if and only if
$e / \gcd(\alpha, e)$ is odd. -/
theorem isPlanar_C_mul_X_pow_prime_pow_mul_add_one_iff
    {K : Type*} [Field K] [Fintype K] {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Fintype.card K = p ^ e)
    {b : K} (hb : b ≠ 0) (n α : ℕ) :
    Polynomial.IsPlanar (C b * X ^ (p ^ n * (p ^ α + 1)) : K[X]) ↔ Odd (e / Nat.gcd α e) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_card_eq_prime_pow hp hcard
  have hcomp : (X ^ (p ^ n * (p ^ α + 1)) : K[X]) = (X ^ (p ^ α + 1)).comp (X ^ p ^ n) := by
    rw [X_pow_comp, ← pow_mul]
  rw [Polynomial.isPlanar_C_mul_iff hb, hcomp,
    Polynomial.isPlanar_comp_X_pow_prime_pow_iff,
    isPlanar_X_pow_prime_pow_add_one_iff hp hp2 hcard α]

end FiniteField

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

namespace Polynomial

/-- The quadratic monomial $X^2 \in \mathbb{F}_3[X]$ is Dembowski–Ostrom for $p = 3$. -/
theorem isDembowskiOstrom_X_sq_zmod_three :
    IsDembowskiOstrom 3 (X ^ 2 : (ZMod 3)[X]) := by
  simpa using IsDembowskiOstrom.X_pow (R := ZMod 3) 3 0 0

/-- The quadratic monomial $X^2 \in \mathbb{F}_3[X]$ is planar. -/
theorem isPlanar_X_sq_zmod_three : IsPlanar (X ^ 2 : (ZMod 3)[X]) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 3) = 3 ^ 1 := by simp
  have h := FiniteField.isPlanar_X_pow_prime_pow_add_one_iff (K := ZMod 3)
    (p := 3) (e := 1) (by decide) (by decide) hcard 0
  simpa using h.mpr ⟨0, rfl⟩

/-- The quadratic monomial $X^2 \in \mathbb{F}_5[X]$ is planar. -/
theorem isPlanar_X_sq_zmod_five : IsPlanar (X ^ 2 : (ZMod 5)[X]) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 5) = 5 ^ 1 := by simp
  have h := FiniteField.isPlanar_X_pow_prime_pow_add_one_iff (K := ZMod 5)
    (p := 5) (e := 1) (by decide) (by decide) hcard 0
  simpa using h.mpr ⟨0, rfl⟩

/-- The zero polynomial over $\mathbb{F}_5$ is not planar. -/
theorem not_isPlanar_zero_zmod_five : ¬ IsPlanar (0 : (ZMod 5)[X]) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using not_isPlanar_C (R := ZMod 5) 0

/-- The quartic monomial $X^4 \in \mathbb{F}_5[X]$ is not Dembowski–Ostrom for $p = 5$. -/
theorem not_isDembowskiOstrom_X_pow_four_zmod_five :
    ¬ IsDembowskiOstrom 5 (X ^ 4 : (ZMod 5)[X]) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  rcases h 4 (by simp) with ⟨i, j, hij⟩
  have hi : i = 0 := by
    by_contra hi0
    have h5 : 5 ^ 1 ≤ 5 ^ i := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hi0)
    have h0 : 0 ≤ 5 ^ j := Nat.zero_le _
    omega
  have hj : j = 0 := by
    by_contra hj0
    have h5 : 5 ^ 1 ≤ 5 ^ j := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hj0)
    have h0 : 0 ≤ 5 ^ i := Nat.zero_le _
    omega
  subst hi; subst hj; omega

/-- The quartic monomial $X^4 \in \mathbb{F}_5[X]$ is not planar. -/
theorem not_isPlanar_X_pow_four_zmod_five : ¬ IsPlanar (X ^ 4 : (ZMod 5)[X]) := by
  intro h
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have hbij := (isPlanar_iff_bijective_sub.mp h) 1 h10
  have heq : (X ^ 4 : (ZMod 5)[X]).eval (1 + 1) - (X ^ 4 : (ZMod 5)[X]).eval 1 =
      (X ^ 4 : (ZMod 5)[X]).eval (2 + 1) - (X ^ 4 : (ZMod 5)[X]).eval 2 := by
    simp only [eval_pow, eval_X]
    decide
  exact (by decide : (1 : ZMod 5) ≠ 2) (hbij.1 heq)

/-- In characteristic $2$, the quadratic monomial $X^2 \in \mathbb{F}_2[X]$ is not planar. -/
theorem not_isPlanar_X_sq_zmod_two : ¬ IsPlanar (X ^ 2 : (ZMod 2)[X]) :=
  fun h ↦ h.not_char_two inferInstance

end Polynomial

namespace FiniteField

/-- Over $\mathbb{F}_9$, the Dembowski–Ostrom monomial $X^4 = X^{3^1 + 1}$ is not planar
because $2 / \gcd(1, 2) = 2$ is even. -/
theorem not_isPlanar_X_pow_four_galoisField_three_two :
    ¬ Polynomial.IsPlanar (X ^ 4 : (GaloisField 3 2)[X]) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, _root_.GaloisField.card 3 2 (by omega)]
  have h := isPlanar_X_pow_prime_pow_add_one_iff (K := GaloisField 3 2)
    (p := 3) (e := 2) (by decide) (by decide) hcard 1
  intro hpl
  rcases h.mp (by simpa using hpl) with ⟨k, hk⟩
  have : 2 / Nat.gcd 1 2 = 2 := by decide
  omega

/-- Over $\mathbb{F}_{243}$, the non-quadratic Dembowski–Ostrom monomial $X^4 = X^{3^1 + 1}$ is
planar because $5 / \gcd(1, 5) = 5$ is odd. -/
theorem isPlanar_X_pow_four_galoisField_three_five :
    Polynomial.IsPlanar (X ^ 4 : (GaloisField 3 5)[X]) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 3 5) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card, _root_.GaloisField.card 3 5 (by omega)]
  have h := isPlanar_X_pow_prime_pow_add_one_iff (K := GaloisField 3 5)
    (p := 3) (e := 5) (by decide) (by decide) hcard 1
  simpa using h.mpr ⟨2, by decide⟩

end FiniteField

end PaperLib

end
