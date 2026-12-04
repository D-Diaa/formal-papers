module

public import PaperLib.NumberTheory.UnitEquation.ExceptionalUnit
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Radical.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.NumberTheory.FLT.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Polynomial Mason--Stothers $S$-Unit Bounds, Laurent Rigidity, and Polynomial Fermat

This module develops polynomial $S$-supported elements, Mason--Stothers degree bounds for
polynomial $S$-unit triples, constant rigidity of exceptional units in univariate Laurent
polynomial rings, and the generalized polynomial Fermat--Catalan theorem and Fermat's Last Theorem
in $k[X]$ via Frobenius contraction descent, following:

1. **Polynomial $S$-supported elements (`Polynomial.IsSSupported`)**: over an arbitrary field $k$
   and finite set $S \subseteq k[X]$, a polynomial $f \in k[X]$ is $S$-supported if $f \neq 0$ and
   every normalized irreducible factor of $f$ lies in $S$ (equivalently, `primeFactors f ⊆ S` or
   every monic irreducible divisor of $f$ belongs to $S$). We establish closure under
   multiplication, powers, nonzero scalar multiplication, and enlarging $S$, characterize constant
   and $\emptyset$-supported polynomials, and prove radical divisibility
   `radical f ∣ ∏ P ∈ S, P` and the degree bound `(radical f).natDegree ≤ ∑ P ∈ S, P.natDegree`
   whenever `∀ P ∈ S, P ≠ 0` (and in particular when `∀ P ∈ S, P.Monic ∧ Irreducible P`).
2. **Mason--Stothers polynomial $S$-unit degree bounds and Laurent unit rigidity**: for coprime
   $S$-supported polynomials $a, b, c \in k[X]$ with $a + b + c = 0$ and non-vanishing derivative
   triple $(a', b', c') \neq (0, 0, 0)$ (or positive maximum degree when $\mathrm{char}(k) = 0$),
   $S$ is nonempty and
   $\max(\deg a, \deg b, \deg c) + 1 \le \deg \mathrm{rad}(a b c) \le \sum_{P \in S} \deg P$.
   In the Laurent polynomial ring $R[T; T^{-1}]$ over any commutative ring $R$ without zero
   divisors, an element $u$ satisfies `IsUnit u ∧ IsUnit (1 - u)` if and only if $u = C(r)$ for an
   exceptional unit $r \in R$, specializing over any field $k$ to constants $r \in k \setminus
   \{0, 1\}$ and rigidifying all unit solutions $(u, v) \in k[T; T^{-1}]^\times \times
   k[T; T^{-1}]^\times$ of $u + v = 1$.
3. **Polynomial Fermat--Catalan inequality, Frobenius descent, and Fermat's Last Theorem in
   $k[X]$**: for coprime nonzero polynomials $a, b, c \in k[X]$ satisfying
   $u_1 a^p + u_2 b^q + u_3 c^r = 0$ with $p, q, r \ge 1$ and $u_1, u_2, u_3 \in k^\times$, non-zero
   power derivatives force $\max(p \deg a, q \deg b, r \deg c) + 1 \le \deg a + \deg b + \deg c$
   and $p q r < q r + p r + p q$ (i.e., $1 < 1/p + 1/q + 1/r$ in $\mathbb{Q}$). When
   $(p : k), (q : k), (r : k) \neq 0$ and $q r + p r + p q \le p q r$, Frobenius contraction
   descent forces $\deg a = \deg b = \deg c = 0$, yielding Fermat's Last Theorem in $k[X]$ for
   $n \ge 3$ with $(n : k) \neq 0$, complemented by sharpness witnesses at $n = 2$ and in prime
   characteristic $\ell \ge 3$, as well as concrete non-vacuity and non-tautology witnesses over
   $\mathbb{Q}[X]$ and $\mathbb{Q}[T; T^{-1}]$.

## Main declarations

* `Polynomial.IsSSupported`, `Polynomial.isSSupported_def`, `Polynomial.isSSupported_iff`,
  `Polynomial.isSSupported_iff_primeFactors_subset`,
  `Polynomial.isSSupported_iff_monic_irreducible_dvd`: polynomial $S$-support predicate and
  factorization characterizations.
* `Polynomial.IsSSupported.ne_zero`, `Polynomial.IsSSupported.primeFactors_subset`,
  `Polynomial.IsSSupported.mono`, `Polynomial.IsSSupported.of_isUnit`,
  `Polynomial.isSSupported_one`, `Polynomial.not_isSSupported_zero`,
  `Polynomial.IsSSupported.mul`, `Polynomial.IsSSupported.pow`, `Polynomial.IsSSupported.C_mul`,
  `Polynomial.isSSupported_neg_iff`, `Polynomial.isSSupported_C_iff`,
  `Polynomial.isSSupported_of_mem`, `Polynomial.isSSupported_empty_iff`,
  `Polynomial.isSSupported_empty_iff_isUnit`, `Polynomial.IsSSupported.radical_dvd_prod`,
  `Polynomial.IsSSupported.natDegree_radical_le_sum_natDegree`,
  `Polynomial.IsSSupported.natDegree_radical_le_sum_natDegree_of_monic_irreducible`: algebraic
  closure rules, empty-support characterizations, and radical divisibility/degree bounds.
* `Polynomial.max_natDegree_add_one_le_natDegree_radical_of_isSSupported`,
  `Polynomial.natDegree_radical_mul_le_sum_natDegree_of_isSSupported`,
  `Polynomial.max_natDegree_add_one_le_sum_natDegree_of_isSSupported`,
  `Polynomial.nonempty_of_isSSupported_add_eq_zero`,
  `Polynomial.max_natDegree_add_one_le_sum_natDegree_of_isSSupported_monic_irreducible`,
  `Polynomial.nonempty_and_max_natDegree_add_one_le_sum_of_charZero`,
  `Polynomial.nonempty_and_max_natDegree_add_one_le_sum_of_charZero_monic_irreducible`:
  Mason--Stothers $S$-unit degree bounds and characteristic-zero corollaries.
* `LaurentPolynomial.isExceptionalUnit_iff`,
  `LaurentPolynomial.exceptionalUnitSet_eq_image_C`,
  `LaurentPolynomial.isExceptionalUnit_iff_of_field`,
  `LaurentPolynomial.exceptionalUnitSet_field`,
  `LaurentPolynomial.isUnit_and_isUnit_one_sub_iff`,
  `LaurentPolynomial.isUnit_and_isUnit_one_sub_iff_of_field`,
  `LaurentPolynomial.units_add_eq_one_iff`: constant rigidity of exceptional units (`E(R[T; T⁻¹])`
  and `E(k[T; T⁻¹])`) and two-term unit equations in $R[T; T^{-1}]$ and $k[T; T^{-1}]$.
* `Polynomial.max_mul_natDegree_add_one_le_of_pow_sum_eq_zero`,
  `Polynomial.mul_lt_add_of_pow_sum_eq_zero`,
  `Polynomial.one_lt_inv_add_inv_add_inv_of_pow_sum_eq_zero`: separable polynomial Fermat--Catalan
  degree and exponent inequalities complementing Mathlib's `Polynomial.flt_catalan`.
* `Polynomial.natDegree_eq_zero_of_pow_add_pow_add_pow_eq_zero`,
  `Polynomial.natDegree_eq_zero_of_pow_add_pow_eq_pow_charZero`,
  `Polynomial.sq_add_sq_eq_sq_pythagorean_witness`,
  `Polynomial.pow_char_add_pow_char_eq_one_witness`: homogeneous and characteristic-zero
  specializations of Mathlib's `Polynomial.flt_catalan` and `Polynomial.flt`, together with
  sharpness witnesses for $n = 2$ and $n = \mathrm{char}(k)$.
-/

public section

open UniqueFactorizationMonoid
open scoped LaurentPolynomial

namespace Polynomial

section SSupported

variable {k : Type*} [Field k]

/-- Scoped classical `StrongNormalizedGCDMonoid` instance on a field `k` at low priority inside
`namespace Polynomial` so that `UniqueFactorizationMonoid.normalizedFactors` and
`UniqueFactorizationMonoid.radical` on `k[X]` are available without requiring `[DecidableEq k]` in
public signatures and without polluting global typeclass synthesis on arbitrary fields, while
remaining equal by `Subsingleton.elim` on `DecidableEq k` to Mathlib's decidable instance. -/
noncomputable scoped instance (priority := 50) instStrongNormalizedGCDMonoidOfField :
    StrongNormalizedGCDMonoid k :=
  @CommGroupWithZero.instStrongNormalizedGCDMonoid k _ (Classical.decEq k)

private lemma strongNormalizedGCDMonoid_eq [inst : DecidableEq k] :
    instStrongNormalizedGCDMonoidOfField =
      @CommGroupWithZero.instStrongNormalizedGCDMonoid k _ inst :=
  congrArg (@CommGroupWithZero.instStrongNormalizedGCDMonoid k _) (Subsingleton.elim _ _)

/-- A polynomial `f : k[X]` over a field `k` is *$S$-supported* for a finite set `S : Finset k[X]`
if `f ≠ 0` and every normalized irreducible factor of `f` belongs to `S`. -/
def IsSSupported (S : Finset k[X]) (f : k[X]) : Prop :=
  f ≠ 0 ∧ ∀ p ∈ normalizedFactors f, p ∈ S

/-- Definitional characterization of `Polynomial.IsSSupported`. -/
theorem isSSupported_def (S : Finset k[X]) (f : k[X]) :
    IsSSupported S f ↔ f ≠ 0 ∧ ∀ p ∈ normalizedFactors f, p ∈ S :=
  Iff.rfl

/-- Unfolding `@[simp]` characterization of `Polynomial.IsSSupported`. -/
@[simp, grind =]
theorem isSSupported_iff {S : Finset k[X]} {f : k[X]} :
    IsSSupported S f ↔ f ≠ 0 ∧ ∀ p ∈ normalizedFactors f, p ∈ S :=
  Iff.rfl

/-- `f : k[X]` is $S$-supported if and only if `f ≠ 0` and its finite set of normalized prime
factors `primeFactors f` is a subset of `S`. -/
theorem isSSupported_iff_primeFactors_subset {S : Finset k[X]} {f : k[X]} :
    IsSSupported S f ↔ f ≠ 0 ∧ primeFactors f ⊆ S := by
  simp only [isSSupported_iff, Finset.subset_iff, mem_primeFactors]

/-- Over a field `k`, a polynomial `f` is $S$-supported if and only if `f ≠ 0` and every monic
irreducible divisor `p` of `f` belongs to `S`. -/
theorem isSSupported_iff_monic_irreducible_dvd {S : Finset k[X]} {f : k[X]} :
    IsSSupported S f ↔ f ≠ 0 ∧ ∀ p : k[X], p.Monic → Irreducible p → p ∣ f → p ∈ S := by
  rw [isSSupported_iff]
  classical
  refine and_congr_right fun hf ↦ ?_
  constructor
  · intro h p hmon hirr hdvd
    apply h p
    rw [strongNormalizedGCDMonoid_eq, Polynomial.mem_normalizedFactors_iff hf]
    exact ⟨hirr, hmon, hdvd⟩
  · intro h p hp
    rw [strongNormalizedGCDMonoid_eq, Polynomial.mem_normalizedFactors_iff hf] at hp
    exact h p hp.2.1 hp.1 hp.2.2

/-- Every $S$-supported polynomial is nonzero. -/
theorem IsSSupported.ne_zero {S : Finset k[X]} {f : k[X]} (hf : IsSSupported S f) : f ≠ 0 :=
  hf.1

/-- The prime factor finset of an $S$-supported polynomial is contained in `S`. -/
theorem IsSSupported.primeFactors_subset {S : Finset k[X]} {f : k[X]} (hf : IsSSupported S f) :
    primeFactors f ⊆ S :=
  (isSSupported_iff_primeFactors_subset.mp hf).2

/-- Monotonicity of $S$-support with respect to inclusion of finite support sets. -/
theorem IsSSupported.mono {S T : Finset k[X]} {f : k[X]} (hST : S ⊆ T) (hf : IsSSupported S f) :
    IsSSupported T f :=
  ⟨hf.1, fun p hp ↦ hST (hf.2 p hp)⟩

/-- Any unit polynomial in `k[X]` is $S$-supported for every finite set `S`. -/
theorem IsSSupported.of_isUnit {S : Finset k[X]} {f : k[X]} (hf : IsUnit f) :
    IsSSupported S f := by
  rw [isSSupported_iff_primeFactors_subset, primeFactors_of_isUnit hf]
  exact ⟨hf.ne_zero, Finset.empty_subset S⟩

/-- The identity polynomial `1` is $S$-supported for every finite set `S`. -/
theorem isSSupported_one (S : Finset k[X]) : IsSSupported S (1 : k[X]) :=
  IsSSupported.of_isUnit isUnit_one

/-- The zero polynomial `0` is never $S$-supported. -/
theorem not_isSSupported_zero (S : Finset k[X]) : ¬ IsSSupported S (0 : k[X]) :=
  fun h ↦ h.ne_zero rfl

/-- Product closure: if `f` and `g` are $S$-supported in `k[X]`, then `f * g` is $S$-supported. -/
theorem IsSSupported.mul {S : Finset k[X]} {f g : k[X]}
    (hf : IsSSupported S f) (hg : IsSSupported S g) :
    IsSSupported S (f * g) := by
  classical
  rw [isSSupported_iff_primeFactors_subset] at hf hg ⊢
  refine ⟨mul_ne_zero hf.1 hg.1, ?_⟩
  rw [primeFactors_mul_eq_union hf.1 hg.1]
  exact Finset.union_subset hf.2 hg.2

/-- Power closure: for every `n : ℕ`, if `f` is $S$-supported in `k[X]`, then `f ^ n` is
$S$-supported. -/
theorem IsSSupported.pow {S : Finset k[X]} {f : k[X]} (hf : IsSSupported S f) (n : ℕ) :
    IsSSupported S (f ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [pow_zero] using isSSupported_one S
  · rw [isSSupported_iff_primeFactors_subset] at hf ⊢
    refine ⟨pow_ne_zero n hf.1, ?_⟩
    rw [primeFactors_pow f hn]
    exact hf.2

/-- Closure under nonzero scalar multiplication: if `c ≠ 0` and `f` is $S$-supported, then
`C c * f` is $S$-supported. -/
theorem IsSSupported.C_mul {S : Finset k[X]} {f : k[X]} {c : k} (hc : c ≠ 0)
    (hf : IsSSupported S f) :
    IsSSupported S (C c * f) :=
  (IsSSupported.of_isUnit (Polynomial.isUnit_C.mpr hc.isUnit)).mul hf

/-- Negation preserves $S$-support in `k[X]`. -/
theorem isSSupported_neg_iff {S : Finset k[X]} {f : k[X]} :
    IsSSupported S (-f) ↔ IsSSupported S f := by
  have hassoc : Associated (-f) f := Associated.rfl.neg_left
  simp only [isSSupported_iff_primeFactors_subset, neg_ne_zero, hassoc.primeFactors_eq]

/-- A constant polynomial `C c` is $S$-supported if and only if `c ≠ 0`. -/
theorem isSSupported_C_iff {S : Finset k[X]} {c : k} :
    IsSSupported S (C c) ↔ c ≠ 0 := by
  refine ⟨fun h ↦ C_ne_zero.mp h.ne_zero, fun hc ↦ ?_⟩
  exact IsSSupported.of_isUnit (Polynomial.isUnit_C.mpr hc.isUnit)

/-- A monic irreducible polynomial `P` belonging to `S` is $S$-supported. -/
theorem isSSupported_of_mem {S : Finset k[X]} {P : k[X]} (hP : P ∈ S)
    (hmon : P.Monic) (hirr : Irreducible P) :
    IsSSupported S P := by
  rw [isSSupported_iff_monic_irreducible_dvd]
  refine ⟨hmon.ne_zero, fun p hpmon hpirr hdvd ↦ ?_⟩
  have hassoc : Associated p P := hpirr.associated_of_dvd hirr hdvd
  have heq : p = P := hassoc.eq_of_normalized hpmon.normalize_eq_self hmon.normalize_eq_self
  rwa [heq]

/-- A polynomial `f : k[X]` is $\emptyset$-supported if and only if it is a unit in `k[X]`. -/
theorem isSSupported_empty_iff_isUnit {f : k[X]} :
    IsSSupported ∅ f ↔ IsUnit f := by
  rw [isSSupported_iff_primeFactors_subset, Finset.subset_empty]
  exact ⟨fun ⟨hf, hpf⟩ ↦ (primeFactors_eq_empty_iff hf).mp hpf,
    fun hu ↦ ⟨hu.ne_zero, primeFactors_of_isUnit hu⟩⟩

/-- For `S = ∅` over an arbitrary field `k`, `f : k[X]` is $\emptyset$-supported if and only if
`f ≠ 0` and `f.natDegree = 0`. -/
theorem isSSupported_empty_iff {f : k[X]} :
    IsSSupported ∅ f ↔ f ≠ 0 ∧ f.natDegree = 0 := by
  rw [isSSupported_empty_iff_isUnit]
  constructor
  · intro hu
    exact ⟨hu.ne_zero, natDegree_eq_zero_of_isUnit hu⟩
  · rintro ⟨hf, hdeg⟩
    rw [natDegree_eq_zero] at hdeg
    obtain ⟨c, rfl⟩ := hdeg
    exact Polynomial.isUnit_C.mpr (C_ne_zero.mp hf).isUnit

/-- If `f : k[X]` is $S$-supported, then its squarefree radical `radical f` divides the product
`∏ P ∈ S, P`. -/
theorem IsSSupported.radical_dvd_prod {S : Finset k[X]} {f : k[X]} (hf : IsSSupported S f) :
    radical f ∣ ∏ P ∈ S, P := by
  simpa only [radical, id_eq] using Finset.prod_dvd_prod_of_subset _ _ id hf.primeFactors_subset

/-- If `f : k[X]` is $S$-supported and every polynomial in `S` is nonzero, then
`(radical f).natDegree ≤ ∑ P ∈ S, P.natDegree`. -/
theorem IsSSupported.natDegree_radical_le_sum_natDegree {S : Finset k[X]}
    (hS : ∀ P ∈ S, P ≠ 0) {f : k[X]} (hf : IsSSupported S f) :
    (radical f).natDegree ≤ ∑ P ∈ S, P.natDegree := by
  have hprod_ne : (∏ P ∈ S, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  exact (natDegree_le_of_dvd hf.radical_dvd_prod hprod_ne).trans
    (natDegree_prod S id hS).le

/-- Specialization of `IsSSupported.natDegree_radical_le_sum_natDegree` to finite sets `S` of
monic irreducible polynomials. -/
theorem IsSSupported.natDegree_radical_le_sum_natDegree_of_monic_irreducible {S : Finset k[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {f : k[X]} (hf : IsSSupported S f) :
    (radical f).natDegree ≤ ∑ P ∈ S, P.natDegree :=
  hf.natDegree_radical_le_sum_natDegree fun P hP ↦ (hS P hP).1.ne_zero

end SSupported

/-! ### Mason--Stothers polynomial $S$-unit degree bounds -/

section MasonStothersSUnit

variable {k : Type*} [Field k]

/-- **Mason--Stothers radical bound for $S$-supported triples.** If `a, b, c : k[X]` are
$S$-supported polynomials satisfying `IsCoprime a b`, `a + b + c = 0`, and
`¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)`, then
`max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ (radical (a * b * c)).natDegree`. -/
theorem max_natDegree_add_one_le_natDegree_radical_of_isSSupported {S : Finset k[X]}
    {a b c : k[X]} (ha : IsSSupported S a) (hb : IsSSupported S b) (hc : IsSSupported S c)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hderiv : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)) :
    max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ (radical (a * b * c)).natDegree := by
  classical
  rcases Polynomial.abc ha.ne_zero hb.ne_zero hc.ne_zero hab hsum with ⟨hda, hdb, hdc⟩ | hd0
  · rw [← strongNormalizedGCDMonoid_eq] at hda hdb hdc
    omega
  · exact absurd hd0 hderiv

/-- For $S$-supported polynomials `a, b, c : k[X]` over a finite set `S` of nonzero polynomials,
the degree of `radical (a * b * c)` is bounded above by `∑ P ∈ S, P.natDegree`. -/
theorem natDegree_radical_mul_le_sum_natDegree_of_isSSupported {S : Finset k[X]}
    (hS : ∀ P ∈ S, P ≠ 0) {a b c : k[X]}
    (ha : IsSSupported S a) (hb : IsSSupported S b) (hc : IsSSupported S c) :
    (radical (a * b * c)).natDegree ≤ ∑ P ∈ S, P.natDegree :=
  ((ha.mul hb).mul hc).natDegree_radical_le_sum_natDegree hS

/-- **Mason--Stothers polynomial $S$-unit degree bound.** Let `S : Finset k[X]` satisfy
`∀ P ∈ S, P ≠ 0`. If `a, b, c : k[X]` are $S$-supported polynomials with `IsCoprime a b`,
`a + b + c = 0`, and `¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)`, then
`max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ ∑ P ∈ S, P.natDegree`. -/
theorem max_natDegree_add_one_le_sum_natDegree_of_isSSupported {S : Finset k[X]}
    (hS : ∀ P ∈ S, P ≠ 0) {a b c : k[X]}
    (ha : IsSSupported S a) (hb : IsSSupported S b) (hc : IsSSupported S c)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hderiv : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)) :
    max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ ∑ P ∈ S, P.natDegree :=
  (max_natDegree_add_one_le_natDegree_radical_of_isSSupported ha hb hc hab hsum hderiv).trans
    (natDegree_radical_mul_le_sum_natDegree_of_isSSupported hS ha hb hc)

/-- Under the hypotheses of `max_natDegree_add_one_le_sum_natDegree_of_isSSupported`, the support
set `S` is necessarily nonempty. -/
theorem nonempty_of_isSSupported_add_eq_zero {S : Finset k[X]}
    (hS : ∀ P ∈ S, P ≠ 0) {a b c : k[X]}
    (ha : IsSSupported S a) (hb : IsSSupported S b) (hc : IsSSupported S c)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hderiv : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)) :
    S.Nonempty := by
  have hle := max_natDegree_add_one_le_sum_natDegree_of_isSSupported hS ha hb hc hab hsum hderiv
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  subst hEmpty
  simp only [Finset.sum_empty] at hle
  omega

/-- **Mason--Stothers $S$-unit bound for monic irreducible supports.** Let `S : Finset k[X]` be a
finite set of monic irreducible polynomials, and let `a, b, c : k[X]` be $S$-supported polynomials
with `IsCoprime a b`, `a + b + c = 0`, and non-vanishing derivative triple. Then `S.Nonempty`,
`max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ (radical (a * b * c)).natDegree`, and
`(radical (a * b * c)).natDegree ≤ ∑ P ∈ S, P.natDegree`. -/
theorem max_natDegree_add_one_le_sum_natDegree_of_isSSupported_monic_irreducible {S : Finset k[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {a b c : k[X]}
    (ha : IsSSupported S a) (hb : IsSSupported S b) (hc : IsSSupported S c)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hderiv : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0)) :
    S.Nonempty ∧
      max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      (radical (a * b * c)).natDegree ≤ ∑ P ∈ S, P.natDegree := by
  have hS0 : ∀ P ∈ S, P ≠ 0 := fun P hP ↦ (hS P hP).1.ne_zero
  exact ⟨nonempty_of_isSSupported_add_eq_zero hS0 ha hb hc hab hsum hderiv,
    max_natDegree_add_one_le_natDegree_radical_of_isSSupported ha hb hc hab hsum hderiv,
    natDegree_radical_mul_le_sum_natDegree_of_isSSupported hS0 ha hb hc⟩

/-- **Characteristic-zero Mason--Stothers $S$-unit corollary.** Over a field `k` of characteristic
zero, if `S : Finset k[X]` consists of nonzero polynomials and `a, b, c : k[X]` are $S$-supported
with `IsCoprime a b`, `a + b + c = 0`, and `0 < max (max a.natDegree b.natDegree) c.natDegree`,
then `S.Nonempty` and `max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ ∑ P ∈ S, P.natDegree`. -/
theorem nonempty_and_max_natDegree_add_one_le_sum_of_charZero [CharZero k] {S : Finset k[X]}
    (hS : ∀ P ∈ S, P ≠ 0) {a b c : k[X]}
    (ha : IsSSupported S a) (hb : IsSSupported S b) (hc : IsSSupported S c)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hpos : 0 < max (max a.natDegree b.natDegree) c.natDegree) :
    S.Nonempty ∧ max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ ∑ P ∈ S, P.natDegree := by
  have hderiv : ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0) := by
    rintro ⟨hda, hdb, hdc⟩
    rw [eq_C_of_derivative_eq_zero hda, eq_C_of_derivative_eq_zero hdb,
      eq_C_of_derivative_eq_zero hdc] at hpos
    simp only [natDegree_C, max_self, lt_self_iff_false] at hpos
  exact ⟨nonempty_of_isSSupported_add_eq_zero hS ha hb hc hab hsum hderiv,
    max_natDegree_add_one_le_sum_natDegree_of_isSSupported hS ha hb hc hab hsum hderiv⟩

/-- Specialization of `nonempty_and_max_natDegree_add_one_le_sum_of_charZero` to finite sets `S`
of monic irreducible polynomials over a field `k` of characteristic zero. -/
theorem nonempty_and_max_natDegree_add_one_le_sum_of_charZero_monic_irreducible [CharZero k]
    {S : Finset k[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {a b c : k[X]}
    (ha : IsSSupported S a) (hb : IsSSupported S b) (hc : IsSSupported S c)
    (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hpos : 0 < max (max a.natDegree b.natDegree) c.natDegree) :
    S.Nonempty ∧ max (max a.natDegree b.natDegree) c.natDegree + 1 ≤ ∑ P ∈ S, P.natDegree :=
  nonempty_and_max_natDegree_add_one_le_sum_of_charZero (fun P hP ↦ (hS P hP).1.ne_zero)
    ha hb hc hab hsum hpos

end MasonStothersSUnit

/-! ### Polynomial Fermat--Catalan inequality, Frobenius descent, and FLT in $k[X]$ -/

section FermatCatalan

variable {k : Type*} [Field k]

/-- **Separable weighted polynomial Fermat--Catalan degree bound.** Let `p, q, r ≥ 1`, let
`u₁, u₂, u₃ ∈ k` be nonzero scalars, and let `a, b, c ∈ k[X]` be nonzero polynomials satisfying
`IsCoprime a b`, `C u₁ * a ^ p + C u₂ * b ^ q + C u₃ * c ^ r = 0`, and
`¬ (derivative (a ^ p) = 0 ∧ derivative (b ^ q) = 0 ∧ derivative (c ^ r) = 0)`. Then
`max (max (p * a.natDegree) (q * b.natDegree)) (r * c.natDegree) + 1 ≤
a.natDegree + b.natDegree + c.natDegree`. -/
theorem max_mul_natDegree_add_one_le_of_pow_sum_eq_zero
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {u₁ u₂ u₃ : k} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : C u₁ * a ^ p + C u₂ * b ^ q + C u₃ * c ^ r = 0)
    (hderiv : ¬ (derivative (a ^ p) = 0 ∧ derivative (b ^ q) = 0 ∧ derivative (c ^ r) = 0)) :
    max (max (p * a.natDegree) (q * b.natDegree)) (r * c.natDegree) + 1 ≤
      a.natDegree + b.natDegree + c.natDegree := by
  have hCu₁ : C u₁ ≠ 0 := C_ne_zero.mpr hu₁
  have hCu₂ : C u₂ ≠ 0 := C_ne_zero.mpr hu₂
  have hCu₃ : C u₃ ≠ 0 := C_ne_zero.mpr hu₃
  have hap : a ^ p ≠ 0 := pow_ne_zero p ha
  have hbq : b ^ q ≠ 0 := pow_ne_zero q hb
  have hcr : c ^ r ≠ 0 := pow_ne_zero r hc
  have hCu₁_unit : IsUnit (C u₁) := Polynomial.isUnit_C.mpr hu₁.isUnit
  have hCu₂_unit : IsUnit (C u₂) := Polynomial.isUnit_C.mpr hu₂.isUnit
  have habp : IsCoprime (C u₁ * a ^ p) (C u₂ * b ^ q) :=
    (isCoprime_mul_units_left hCu₁_unit hCu₂_unit _ _).mpr hab.pow
  classical
  rcases Polynomial.abc (mul_ne_zero hCu₁ hap) (mul_ne_zero hCu₂ hbq) (mul_ne_zero hCu₃ hcr)
      habp hsum with ⟨hda, hdb, hdc⟩ | hd0
  · rw [← strongNormalizedGCDMonoid_eq] at hda hdb hdc
    rw [natDegree_mul hCu₁ hap, natDegree_C, zero_add, natDegree_pow] at hda
    rw [natDegree_mul hCu₂ hbq, natDegree_C, zero_add, natDegree_pow] at hdb
    rw [natDegree_mul hCu₃ hcr, natDegree_C, zero_add, natDegree_pow] at hdc
    have hprod_assoc : Associated
        (C u₁ * a ^ p * (C u₂ * b ^ q) * (C u₃ * c ^ r)) (a ^ p * b ^ q * c ^ r) := by
      have heq : C u₁ * a ^ p * (C u₂ * b ^ q) * (C u₃ * c ^ r) =
          C (u₁ * u₂ * u₃) * (a ^ p * b ^ q * c ^ r) := by
        simp only [map_mul]
        ring
      rw [heq]
      exact associated_unit_mul_left _ _
        (Polynomial.isUnit_C.mpr (mul_ne_zero (mul_ne_zero hu₁ hu₂) hu₃).isUnit)
    have hrad_dvd : radical
        (C u₁ * a ^ p * (C u₂ * b ^ q) * (C u₃ * c ^ r)) ∣ a * b * c := by
      rw [radical_eq_of_associated hprod_assoc]
      refine radical_mul_dvd.trans ?_
      refine (mul_dvd_mul_right radical_mul_dvd _).trans ?_
      rw [radical_pow a (Nat.ne_of_gt hp), radical_pow b (Nat.ne_of_gt hq),
        radical_pow c (Nat.ne_of_gt hr)]
      exact mul_dvd_mul (mul_dvd_mul radical_dvd_self radical_dvd_self) radical_dvd_self
    have habc_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
    have hrad_deg : (radical
        (C u₁ * a ^ p * (C u₂ * b ^ q) * (C u₃ * c ^ r))).natDegree ≤
        a.natDegree + b.natDegree + c.natDegree := by
      refine (natDegree_le_of_dvd hrad_dvd habc_ne).trans ?_
      rw [natDegree_mul (mul_ne_zero ha hb) hc, natDegree_mul ha hb]
    omega
  · exfalso
    apply hderiv
    rw [derivative_C_mul, derivative_C_mul, derivative_C_mul,
      mul_eq_zero_iff_left hCu₁, mul_eq_zero_iff_left hCu₂, mul_eq_zero_iff_left hCu₃] at hd0
    exact hd0

/-- **Separable polynomial Fermat--Catalan exponent inequality.** Under the hypotheses of
`max_mul_natDegree_add_one_le_of_pow_sum_eq_zero`, the exponents satisfy
`p * q * r < q * r + p * r + p * q`. -/
theorem mul_lt_add_of_pow_sum_eq_zero
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {u₁ u₂ u₃ : k} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : C u₁ * a ^ p + C u₂ * b ^ q + C u₃ * c ^ r = 0)
    (hderiv : ¬ (derivative (a ^ p) = 0 ∧ derivative (b ^ q) = 0 ∧ derivative (c ^ r) = 0)) :
    p * q * r < q * r + p * r + p * q := by
  have hdeg := max_mul_natDegree_add_one_le_of_pow_sum_eq_zero hp hq hr hu₁ hu₂ hu₃
    ha hb hc hab hsum hderiv
  set D := a.natDegree + b.natDegree + c.natDegree
  have hpa : p * a.natDegree + 1 ≤ D := by omega
  have hqb : q * b.natDegree + 1 ≤ D := by omega
  have hrc : r * c.natDegree + 1 ≤ D := by omega
  have h1 := Nat.mul_le_mul_left (q * r) hpa
  have h2 := Nat.mul_le_mul_left (p * r) hqb
  have h3 := Nat.mul_le_mul_left (p * q) hrc
  have h123 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have hsum_ineq : p * q * r * D + (q * r + p * r + p * q) ≤ (q * r + p * r + p * q) * D := by
    calc p * q * r * D + (q * r + p * r + p * q)
        = q * r * (p * a.natDegree + 1) + p * r * (q * b.natDegree + 1) +
            p * q * (r * c.natDegree + 1) := by
          dsimp only [D]
          ring
      _ ≤ q * r * D + p * r * D + p * q * D := h123
      _ = (q * r + p * r + p * q) * D := by ring
  by_contra! hle
  have hmul := Nat.mul_le_mul_right D hle
  have hpos : 0 < q * r + p * r + p * q := by nlinarith
  omega

/-- **Rational reciprocal form of the polynomial Fermat--Catalan inequality.** Under the hypotheses
of `max_mul_natDegree_add_one_le_of_pow_sum_eq_zero`, `(1 : ℚ) < 1 / p + 1 / q + 1 / r`. -/
theorem one_lt_inv_add_inv_add_inv_of_pow_sum_eq_zero
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {u₁ u₂ u₃ : k} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : C u₁ * a ^ p + C u₂ * b ^ q + C u₃ * c ^ r = 0)
    (hderiv : ¬ (derivative (a ^ p) = 0 ∧ derivative (b ^ q) = 0 ∧ derivative (c ^ r) = 0)) :
    (1 : ℚ) < 1 / p + 1 / q + 1 / r := by
  have hlt := mul_lt_add_of_pow_sum_eq_zero hp hq hr hu₁ hu₂ hu₃ ha hb hc hab hsum hderiv
  have hpq : (0 : ℚ) < p := by positivity
  have hqq : (0 : ℚ) < q := by positivity
  have hrq : (0 : ℚ) < r := by positivity
  have hlt_rat : ((p * q * r : ℕ) : ℚ) < ((q * r + p * r + p * q : ℕ) : ℚ) := by
    exact_mod_cast hlt
  push_cast at hlt_rat
  rw [div_add_div _ _ hpq.ne' hqq.ne', div_add_div _ _ (mul_ne_zero hpq.ne' hqq.ne') hrq.ne',
    lt_div_iff₀ (by positivity)]
  linarith

/-- **Fermat's Last Theorem in $k[X]$ (homogeneous form).** For `3 ≤ n` with `(n : k) ≠ 0`, any
coprime nonzero polynomials `a, b, c ∈ k[X]` satisfying `a ^ n + b ^ n + c ^ n = 0` have degree
zero (derived directly from Mathlib's `Polynomial.flt_catalan`). -/
theorem natDegree_eq_zero_of_pow_add_pow_add_pow_eq_zero
    {n : ℕ} (hn : 3 ≤ n) (hn_ne : (n : k) ≠ 0)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a ^ n + b ^ n + c ^ n = 0) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hineq : n * n + n * n + n * n ≤ n * n * n := by nlinarith
  have hsum' : C (1 : k) * a ^ n + C (1 : k) * b ^ n + C (1 : k) * c ^ n = 0 := by
    simpa only [map_one, one_mul] using hsum
  exact Polynomial.flt_catalan hn0 hn0 hn0 hineq hn_ne hn_ne hn_ne ha hb hc hab
    one_ne_zero one_ne_zero one_ne_zero hsum'

/-- **Characteristic-zero Fermat's Last Theorem in $k[X]$.** Over a field `k` of characteristic
zero, for every `3 ≤ n` and all coprime nonzero `a, b, c ∈ k[X]` with `a ^ n + b ^ n = c ^ n`,
`a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0` (specializing Mathlib's `Polynomial.flt`). -/
theorem natDegree_eq_zero_of_pow_add_pow_eq_pow_charZero [CharZero k]
    {n : ℕ} (hn : 3 ≤ n) {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (heq : a ^ n + b ^ n = c ^ n) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 :=
  Polynomial.flt hn (Nat.cast_ne_zero.mpr (by omega)) ha hb hc hab heq

/-- **Sharpness at $n = 2$ (Pythagorean polynomial triple).** Whenever `(2 : k) ≠ 0`, the coprime
nonzero polynomials `a = X ^ 2 - 1`, `b = C 2 * X`, `c = X ^ 2 + 1` in `k[X]` satisfy
`a ^ 2 + b ^ 2 = c ^ 2` with `a.natDegree = 2`, `b.natDegree = 1`, and `c.natDegree = 2`. -/
theorem sq_add_sq_eq_sq_pythagorean_witness (h2 : (2 : k) ≠ 0) :
    let a : k[X] := X ^ 2 - 1
    let b : k[X] := C 2 * X
    let c : k[X] := X ^ 2 + 1
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsCoprime a b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
      a.natDegree = 2 ∧ b.natDegree = 1 ∧ c.natDegree = 2 := by
  dsimp only
  have hdeg_a : (X ^ 2 - 1 : k[X]).natDegree = 2 := by
    have h1 : (1 : k[X]).natDegree < (X ^ 2 : k[X]).natDegree := by simp
    rw [natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hdeg_b : (C 2 * X : k[X]).natDegree = 1 := by
    rw [natDegree_C_mul h2, natDegree_X]
  have hdeg_c : (X ^ 2 + 1 : k[X]).natDegree = 2 := by
    have h1 : (1 : k[X]).natDegree < (X ^ 2 : k[X]).natDegree := by simp
    rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have ha0 : (X ^ 2 - 1 : k[X]) ≠ 0 := fun h ↦ by simp [h] at hdeg_a
  have hb0 : (C 2 * X : k[X]) ≠ 0 := fun h ↦ by simp [h] at hdeg_b
  have hc0 : (X ^ 2 + 1 : k[X]) ≠ 0 := fun h ↦ by simp [h] at hdeg_c
  have hcop : IsCoprime (X ^ 2 - 1 : k[X]) (C 2 * X) := by
    refine ⟨-1, C 2⁻¹ * X, ?_⟩
    have hinv : C (2 : k)⁻¹ * C (2 : k) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h2, map_one]
    calc (-1 : k[X]) * (X ^ 2 - 1) + C 2⁻¹ * X * (C 2 * X)
        = -(X ^ 2) + 1 + (C 2⁻¹ * C 2) * X ^ 2 := by ring
      _ = 1 := by rw [hinv]; ring
  have heq : (X ^ 2 - 1 : k[X]) ^ 2 + (C 2 * X) ^ 2 = (X ^ 2 + 1) ^ 2 := by
    have hC2 : (C (2 : k) : k[X]) = 2 := map_ofNat C 2
    rw [hC2]
    ring
  exact ⟨ha0, hb0, hc0, hcop, heq, hdeg_a, hdeg_b, hdeg_c⟩

/-- **Sharpness of `(n : k) ≠ 0` in positive characteristic.** Over a field `k` of odd prime
characteristic `ℓ` (`3 ≤ ℓ`), `ℓ` is odd and the coprime nonzero polynomials `a = X`,
`b = 1 - X`, `c = 1` in `k[X]` satisfy `a ^ ℓ + b ^ ℓ = c ^ ℓ` with `a.natDegree = 1` and
`b.natDegree = 1`. -/
theorem pow_char_add_pow_char_eq_one_witness {ℓ : ℕ} [CharP k ℓ] (hℓ : Nat.Prime ℓ)
    (hℓ3 : 3 ≤ ℓ) :
    Odd ℓ ∧
      let a : k[X] := X
      let b : k[X] := 1 - X
      let c : k[X] := 1
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsCoprime a b ∧ a ^ ℓ + b ^ ℓ = c ^ ℓ ∧
        a.natDegree = 1 ∧ b.natDegree = 1 ∧ c.natDegree = 0 := by
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  refine ⟨hodd, ?_⟩
  dsimp only
  have hdeg_a : (X : k[X]).natDegree = 1 := natDegree_X
  have hdeg_b : (1 - X : k[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt]
    · rw [natDegree_neg, natDegree_X]
    · simp
  have hb0 : (1 - X : k[X]) ≠ 0 := fun h ↦ by simp [h] at hdeg_b
  have hcop : IsCoprime (X : k[X]) (1 - X) := ⟨1, 1, by ring⟩
  have heq : (X : k[X]) ^ ℓ + (1 - X) ^ ℓ = (1 : k[X]) ^ ℓ := by
    rw [← add_pow_char, add_sub_cancel]
  exact ⟨X_ne_zero, hb0, one_ne_zero, hcop, heq, hdeg_a, hdeg_b, natDegree_one⟩

end FermatCatalan

/-! ### Concrete non-vacuity and non-tautology witnesses over $\mathbb{Q}[X]$ -/

section Witnesses

/-- Non-vacuity witness for `Polynomial.IsSSupported` and Mason--Stothers $S$-unit bounds over `ℚ`:
for `S = {X, X - 1}`, the polynomials `a = X - 1`, `b = 1`, `c = -X` are $S$-supported, coprime,
and satisfy `a + b + c = 0` with `max(deg a, deg b, deg c) + 1 = 2 = ∑_{P ∈ S} deg P`. -/
theorem exists_isSSupported_rat_witness :
    ∃ (S : Finset ℚ[X]) (a b c : ℚ[X]),
      (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧
      IsSSupported S a ∧ IsSSupported S b ∧ IsSSupported S c ∧
      IsCoprime a b ∧ a + b + c = 0 ∧
      ¬ (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0) ∧
      max (max a.natDegree b.natDegree) c.natDegree + 1 = ∑ P ∈ S, P.natDegree := by
  have hirr_X1 : Irreducible (X - 1 : ℚ[X]) := by
    simpa only [C_1] using irreducible_X_sub_C (1 : ℚ)
  have hmon_X1 : (X - 1 : ℚ[X]).Monic := by
    simpa only [C_1] using monic_X_sub_C (1 : ℚ)
  have hdeg_X1 : (X - 1 : ℚ[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_sub_C (1 : ℚ)
  refine ⟨{X, X - 1}, X - 1, 1, -X, ?_, ?_, isSSupported_one _, ?_, isCoprime_one_right,
    by ring, ?_, ?_⟩
  · intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact ⟨monic_X, irreducible_X⟩
    · exact ⟨hmon_X1, hirr_X1⟩
  · exact isSSupported_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      hmon_X1 hirr_X1
  · rw [isSSupported_neg_iff]
    exact isSSupported_of_mem (Finset.mem_insert_self X {X - 1}) monic_X irreducible_X
  · intro h
    have hd : derivative (X - 1 : ℚ[X]) = 1 := by simp
    rw [hd] at h
    exact one_ne_zero h.1
  · have hne : (X : ℚ[X]) ≠ X - 1 := by
      intro h
      have h0 := congrArg (eval 0) h
      simp at h0
    rw [Finset.sum_pair hne, hdeg_X1, natDegree_one, natDegree_neg, natDegree_X]
    rfl

/-- Non-tautology witness for `Polynomial.IsSSupported`: `X - 1 : ℚ[X]` is nonzero, monic, and
irreducible, yet not `{X}`-supported. -/
theorem exists_not_isSSupported_rat_witness :
    ∃ f : ℚ[X], f ≠ 0 ∧ ¬ IsSSupported ({X} : Finset ℚ[X]) f := by
  have hirr : Irreducible (X - 1 : ℚ[X]) := by
    simpa only [C_1] using irreducible_X_sub_C (1 : ℚ)
  have hmon : (X - 1 : ℚ[X]).Monic := by
    simpa only [C_1] using monic_X_sub_C (1 : ℚ)
  refine ⟨X - 1, hmon.ne_zero, fun h ↦ ?_⟩
  rw [isSSupported_iff_monic_irreducible_dvd] at h
  have hmem := h.2 (X - 1) hmon hirr dvd_rfl
  rw [Finset.mem_singleton] at hmem
  have h0 := congrArg (eval 0) hmem
  simp at h0

end Witnesses

end Polynomial

/-! ### Laurent polynomial unit equation rigidity -/

namespace LaurentPolynomial

section CommRing

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- **Rigidity of exceptional units in $R[T; T^{-1}]$.** Over any commutative ring `R` without zero
divisors, an element `u : R[T; T⁻¹]` satisfies `IsUnit u ∧ IsUnit (1 - u)` if and only if `u = C r`
for some constant `r : R` with `IsUnit r` and `IsUnit (1 - r)`. -/
theorem isUnit_and_isUnit_one_sub_iff {u : R[T;T⁻¹]} :
    IsUnit u ∧ IsUnit (1 - u) ↔ ∃ r : R, IsUnit r ∧ IsUnit (1 - r) ∧ u = C r := by
  constructor
  · rintro ⟨hu, hv⟩
    nontriviality R
    obtain ⟨r, hr, m, rfl⟩ := isUnit_iff.mp hu
    obtain ⟨s, hs, n, hsn⟩ := isUnit_iff.mp hv
    by_cases hm : m = 0
    · subst hm
      rw [T_zero, mul_one] at hsn ⊢
      refine ⟨r, hr, ?_, rfl⟩
      have h1 : C (1 - r) = 1 - C r := by rw [map_sub, map_one]
      rw [← isUnit_C, h1, ← hsn]
      exact (isUnit_C.mpr hs).mul (isUnit_T n)
    · exfalso
      have hsum : C r * T m + C s * T n = 1 := by
        rw [hsn]
        abel
      have hr0 : r ≠ 0 := hr.ne_zero
      by_cases hnm : n = m
      · subst hnm
        rw [← add_mul, ← map_add] at hsum
        have hc0 := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff 0) hsum
        rw [← single_eq_C_mul_T, ← single_zero_one_eq_one] at hc0
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hm, ite_false,
          ite_true] at hc0
        exact zero_ne_one hc0
      · have hcm := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff m) hsum
        rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_zero_one_eq_one] at hcm
        have hm0 : (0 : ℤ) ≠ m := Ne.symm hm
        simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
          Finsupp.single_apply, ite_true, hnm, hm0, ite_false, add_zero] at hcm
        exact hr0 hcm
  · rintro ⟨r, hr, h1r, rfl⟩
    refine ⟨isUnit_C.mpr hr, ?_⟩
    have hsub : (1 : R[T;T⁻¹]) - C r = C (1 - r) := by rw [map_sub, map_one]
    rw [hsub, isUnit_C]
    exact h1r

/-- **Rigidity of `Ring.IsExceptionalUnit` in $R[T; T^{-1}]$.** Over any commutative ring `R`
without zero divisors, `u : R[T; T⁻¹]` satisfies `Ring.IsExceptionalUnit u` if and only if
`u = C r` for some exceptional unit `r : R`. -/
theorem isExceptionalUnit_iff {u : R[T;T⁻¹]} :
    Ring.IsExceptionalUnit u ↔ ∃ r : R, Ring.IsExceptionalUnit r ∧ u = C r := by
  rw [Ring.isExceptionalUnit_iff, isUnit_and_isUnit_one_sub_iff]
  refine exists_congr fun r ↦ ?_
  rw [Ring.isExceptionalUnit_iff, and_assoc]

variable (R) in
/-- Over a commutative ring `R` without zero divisors, the exceptional unit set of `R[T; T⁻¹]` is
the image of `Ring.exceptionalUnitSet R` under `LaurentPolynomial.C`. -/
theorem exceptionalUnitSet_eq_image_C :
    Ring.exceptionalUnitSet R[T;T⁻¹] = C '' Ring.exceptionalUnitSet R := by
  ext u
  simp only [Ring.mem_exceptionalUnitSet, Set.mem_image, isExceptionalUnit_iff]
  exact ⟨fun ⟨r, hr, hu⟩ ↦ ⟨r, hr, hu.symm⟩, fun ⟨r, hr, hu⟩ ↦ ⟨r, hr, hu.symm⟩⟩

end CommRing

section Field

variable {k : Type*} [Field k]

/-- **Exceptional units of $k[T; T^{-1}]$ over a field.** Over an arbitrary field `k` (of any
characteristic), `u : k[T; T⁻¹]` satisfies `IsUnit u ∧ IsUnit (1 - u)` if and only if `u = C r`
for some constant `r : k` with `r ≠ 0` and `r ≠ 1`. -/
theorem isUnit_and_isUnit_one_sub_iff_of_field {u : k[T;T⁻¹]} :
    IsUnit u ∧ IsUnit (1 - u) ↔ ∃ r : k, r ≠ 0 ∧ r ≠ 1 ∧ u = C r := by
  rw [isUnit_and_isUnit_one_sub_iff]
  refine exists_congr fun r ↦ ?_
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, sub_ne_zero, @ne_comm _ 1 r]

/-- Over an arbitrary field `k`, `u : k[T; T⁻¹]` satisfies `Ring.IsExceptionalUnit u` if and only
if `u = C r` for some `r : k` with `r ≠ 0` and `r ≠ 1`. -/
theorem isExceptionalUnit_iff_of_field {u : k[T;T⁻¹]} :
    Ring.IsExceptionalUnit u ↔ ∃ r : k, r ≠ 0 ∧ r ≠ 1 ∧ u = C r := by
  rw [Ring.isExceptionalUnit_iff, isUnit_and_isUnit_one_sub_iff_of_field]

variable (k) in
/-- **Exceptional unit set of $k[T; T^{-1}]$.** Over any field `k`,
`E(k[T; T⁻¹]) = {C r | r ∈ k \ {0, 1}}`. -/
theorem exceptionalUnitSet_field :
    Ring.exceptionalUnitSet k[T;T⁻¹] = C '' ({0, 1} : Set k)ᶜ := by
  rw [exceptionalUnitSet_eq_image_C, Ring.exceptionalUnitSet_divisionRing]

/-- **Two-term unit equation rigidity in $k[T; T^{-1}]$.** Over an arbitrary field `k`, two units
`u, v : k[T; T⁻¹]ˣ` satisfy `(u : k[T; T⁻¹]) + v = 1` if and only if there exists `r : k` with
`r ≠ 0`, `r ≠ 1`, `(u : k[T; T⁻¹]) = C r`, and `(v : k[T; T⁻¹]) = C (1 - r)`. -/
theorem units_add_eq_one_iff {u v : k[T;T⁻¹]ˣ} :
    (u : k[T;T⁻¹]) + v = 1 ↔
      ∃ r : k, r ≠ 0 ∧ r ≠ 1 ∧ (u : k[T;T⁻¹]) = C r ∧ (v : k[T;T⁻¹]) = C (1 - r) := by
  constructor
  · intro huv
    have hv_eq : (v : k[T;T⁻¹]) = 1 - u := eq_sub_of_add_eq' huv
    have hex : IsUnit (u : k[T;T⁻¹]) ∧ IsUnit (1 - (u : k[T;T⁻¹])) :=
      ⟨u.isUnit, hv_eq ▸ v.isUnit⟩
    obtain ⟨r, hr0, hr1, hu_eq⟩ := isUnit_and_isUnit_one_sub_iff_of_field.mp hex
    refine ⟨r, hr0, hr1, hu_eq, ?_⟩
    rw [hv_eq, hu_eq, map_sub, map_one]
  · rintro ⟨r, -, -, hu_eq, hv_eq⟩
    rw [hu_eq, hv_eq, ← map_add, add_sub_cancel, map_one]

/-- Non-vacuity and non-tautology witness on `ℚ[T; T⁻¹]`: `C 2` satisfies `Ring.IsExceptionalUnit`,
whereas the nonconstant unit monomial `T 1` is a unit that is not an exceptional unit. -/
theorem laurent_exceptional_unit_rat_witness :
    Ring.IsExceptionalUnit (C (2 : ℚ) : ℚ[T;T⁻¹]) ∧
      (IsUnit (T 1 : ℚ[T;T⁻¹]) ∧ ¬ Ring.IsExceptionalUnit (T 1 : ℚ[T;T⁻¹])) := by
  refine ⟨isExceptionalUnit_iff_of_field.mpr ⟨2, by norm_num, by norm_num, rfl⟩,
    isUnit_T 1, fun h1T ↦ ?_⟩
  obtain ⟨r, -, -, hT⟩ := isExceptionalUnit_iff_of_field.mp h1T
  have hc1 := congrArg (fun p : ℚ[T;T⁻¹] ↦ p.coeff 1) hT
  simp at hc1

end Field

end LaurentPolynomial
