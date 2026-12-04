/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.RingDivision
public import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Vanishing Order at the Origin and Polynomial-Branch Pullback

This module develops a characteristic-free API for the vanishing order at the origin of a
multivariate polynomial `p : MvPolynomial σ R`, defined via `Finsupp.degree` on `p.support` and
bridged to `MvPolynomial.orderAt`, together with algebraic, differential, jet-truncation,
substitution, and polynomial-branch pullback contact-multiplicity results. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MvPolynomial.HasOrderAtLeast`: `HasOrderAtLeast k p` states that every monomial
  exponent `d ∈ p.support` has total degree at least `k`.

## Main results

* `PaperLib.MvPolynomial.hasOrderAtLeast_def`,
  `PaperLib.MvPolynomial.hasOrderAtLeast_iff`,
  `PaperLib.MvPolynomial.hasOrderAtLeast_iff_coeff_eq_zero`,
  `PaperLib.MvPolynomial.hasOrderAtLeast_iff_le_orderAt_zero`: equivalent characterizations via
  support degree bounds, vanishing of low-degree coefficients, and `MvPolynomial.orderAt` at `0`.
* `PaperLib.MvPolynomial.hasOrderAtLeast_zero`,
  `PaperLib.MvPolynomial.hasOrderAtLeast_zero_poly`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.mono`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.add`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.C_mul`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.mul`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.pow`: closure and monotonicity properties.
* `PaperLib.MvPolynomial.HasOrderAtLeast.pderiv`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.eval_zero`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.eval_zero_pderiv`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.eval_zero_pderiv_pderiv`,
  `PaperLib.MvPolynomial.eval_zero_add_of_hasOrderAtLeast`,
  `PaperLib.MvPolynomial.eval_zero_pderiv_add_of_hasOrderAtLeast`,
  `PaperLib.MvPolynomial.eval_zero_pderiv_pderiv_add_of_hasOrderAtLeast`,
  `PaperLib.MvPolynomial.HasOrderAtLeast.aeval_of_hasOrderAtLeast`: partial-derivative descent,
  origin evaluation, jet-truncation invariance, and substitution stability.
* `PaperLib.MvPolynomial.pow_X_dvd_aeval_of_hasOrderAtLeast`,
  `PaperLib.MvPolynomial.pow_X_sub_C_dvd_aeval_of_hasOrderAtLeast`,
  `PaperLib.MvPolynomial.coeff_aeval_eq_zero_of_hasOrderAtLeast`,
  `PaperLib.MvPolynomial.coeff_aeval_add_eq_of_hasOrderAtLeast`,
  `PaperLib.MvPolynomial.aeval_add_ne_zero_of_coeff_ne_zero`,
  `PaperLib.MvPolynomial.rootMultiplicity_zero_eq_of_coeff_eq_zero`,
  `PaperLib.MvPolynomial.rootMultiplicity_zero_aeval_add_eq`,
  `PaperLib.MvPolynomial.rootMultiplicity_zero_aeval_add_eq_rootMultiplicity`: polynomial-branch
  pullback divisibility, low-degree coefficient invariance, and contact multiplicity invariance.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, `doi:10.1007/978-1-4612-5350-1`.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, Undergraduate Texts in
  Mathematics, Springer, 2007, `doi:10.1007/978-0-387-35651-8`.
* C. T. C. Wall, *Singular Points of Plane Curves*, London Mathematical Society Student Texts 63,
  Cambridge University Press, 2004, `doi:10.1017/cbo9780511617560`.
* E. Casas-Alvero, *Singularities of Plane Curves*, London Mathematical Society Lecture Note
  Series 276, Cambridge University Press, 2000, `doi:10.1017/cbo9780511569326`.

## Tags

MvPolynomial, vanishing order, jet truncation, polynomial branch, root multiplicity
-/

open MvPolynomial Finsupp

namespace PaperLib.MvPolynomial

/-! ### 1. Vanishing Order at the Origin -/

section VanishingOrder

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `p` has vanishing order at least `k` at the origin if every exponent
vector `d ∈ p.support` has total degree `d.degree ≥ k`. -/
public def HasOrderAtLeast (k : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∀ d ∈ p.support, k ≤ d.degree

/-- Definitional equality for `HasOrderAtLeast`. -/
public lemma hasOrderAtLeast_def (k : ℕ) (p : MvPolynomial σ R) :
    HasOrderAtLeast k p = ∀ d ∈ p.support, k ≤ d.degree := by
  rw [HasOrderAtLeast]

/-- Support-degree characterization of `HasOrderAtLeast`. -/
@[grind =]
public lemma hasOrderAtLeast_iff {k : ℕ} {p : MvPolynomial σ R} :
    HasOrderAtLeast k p ↔ ∀ d ∈ p.support, k ≤ d.degree :=
  Iff.rfl

/-- A multivariate polynomial has vanishing order at least `k` at the origin if and only if all of
its coefficients of total degree strictly less than `k` vanish. -/
public lemma hasOrderAtLeast_iff_coeff_eq_zero {k : ℕ} {p : MvPolynomial σ R} :
    HasOrderAtLeast k p ↔ ∀ d : σ →₀ ℕ, d.degree < k → p.coeff d = 0 := by
  constructor
  · intro hp d hlt
    by_contra hne
    exact (Nat.not_le.mpr hlt) (hp d (MvPolynomial.mem_support_iff.mpr hne))
  · intro h d hd
    by_contra hlt
    exact MvPolynomial.mem_support_iff.mp hd (h d (Nat.lt_of_not_ge hlt))

/-- Bridge between `HasOrderAtLeast` and `MvPolynomial.orderAt`: `p` has vanishing order at least
`k` at the origin if and only if `(k : ℕ∞) ≤ p.orderAt 0`. -/
public theorem hasOrderAtLeast_iff_le_orderAt_zero {k : ℕ} {p : MvPolynomial σ R} :
    HasOrderAtLeast k p ↔ (k : ℕ∞) ≤ p.orderAt 0 := by
  rw [hasOrderAtLeast_iff_coeff_eq_zero, MvPolynomial.le_orderAt_iff]
  simp only [MvPolynomial.taylor_zero, Nat.cast_lt]

/-- Every multivariate polynomial has vanishing order at least `0` at the origin. -/
@[simp]
public lemma hasOrderAtLeast_zero (p : MvPolynomial σ R) : HasOrderAtLeast 0 p :=
  fun _ _ ↦ Nat.zero_le _

/-- The zero polynomial has vanishing order at least `k` at the origin for every `k : ℕ`. -/
@[simp]
public lemma hasOrderAtLeast_zero_poly (k : ℕ) : HasOrderAtLeast k (0 : MvPolynomial σ R) := by
  intro d hd
  simp only [MvPolynomial.support_zero, Finset.notMem_empty] at hd

/-- Monotonicity of `HasOrderAtLeast` in the order threshold. -/
public lemma HasOrderAtLeast.mono {k m : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrderAtLeast m p) (hkm : k ≤ m) : HasOrderAtLeast k p :=
  fun d hd ↦ hkm.trans (hp d hd)

/-- Vanishing order at least `k` at the origin is closed under addition. -/
public lemma HasOrderAtLeast.add {k : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrderAtLeast k p) (hq : HasOrderAtLeast k q) : HasOrderAtLeast k (p + q) := by
  rw [hasOrderAtLeast_iff_coeff_eq_zero] at hp hq ⊢
  intro d hlt
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp d hlt, hq d hlt, add_zero]

/-- Vanishing order at least `k` at the origin is preserved by scalar multiplication via `C`. -/
public lemma HasOrderAtLeast.C_mul {k : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrderAtLeast k p) (c : R) : HasOrderAtLeast k (C c * p) := by
  rw [hasOrderAtLeast_iff_coeff_eq_zero] at hp ⊢
  intro d hlt
  rw [MvPolynomial.coeff_C_mul, hp d hlt, mul_zero]

/-- Vanishing order at the origin is superadditive under multiplication. -/
public lemma HasOrderAtLeast.mul {k m : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrderAtLeast k p) (hq : HasOrderAtLeast m q) : HasOrderAtLeast (k + m) (p * q) := by
  rw [hasOrderAtLeast_iff_le_orderAt_zero] at hp hq ⊢
  rw [Nat.cast_add]
  exact (add_le_add hp hq).trans (MvPolynomial.le_orderAt_mul p q 0)

/-- Vanishing order at the origin scales supermultiplicatively under powers. -/
public lemma HasOrderAtLeast.pow {k : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrderAtLeast k p) (n : ℕ) : HasOrderAtLeast (n * k) (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul hp

/-- Formal partial differentiation lowers the vanishing order at the origin by at most `1`. -/
public lemma HasOrderAtLeast.pderiv {k : ℕ} {p : MvPolynomial σ R} (i : σ)
    (hp : HasOrderAtLeast (k + 1) p) : HasOrderAtLeast k (MvPolynomial.pderiv i p) := by
  rw [hasOrderAtLeast_iff_coeff_eq_zero] at hp ⊢
  intro d hlt
  rw [MvPolynomial.coeff_pderiv]
  have hdeg : (d + Finsupp.single i 1).degree < k + 1 := by
    rw [map_add, Finsupp.degree_single]
    omega
  rw [hp (d + Finsupp.single i 1) hdeg, zero_mul]

/-- A polynomial of vanishing order at least `k ≥ 1` at the origin evaluates to `0` at `0`. -/
public lemma HasOrderAtLeast.eval_zero {k : ℕ} {p : MvPolynomial σ R}
    (hk : 1 ≤ k) (hp : HasOrderAtLeast k p) : eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero]
  exact hasOrderAtLeast_iff_coeff_eq_zero.mp hp 0 (by simp; omega)

/-- A polynomial of vanishing order at least `k ≥ 2` at the origin has vanishing first partial
derivatives at `0`. -/
public lemma HasOrderAtLeast.eval_zero_pderiv {k : ℕ} {p : MvPolynomial σ R} {i : σ}
    (hk : 2 ≤ k) (hp : HasOrderAtLeast k p) : eval 0 (MvPolynomial.pderiv i p) = 0 :=
  ((hp.mono hk).pderiv i).eval_zero le_rfl

/-- A polynomial of vanishing order at least `k ≥ 3` at the origin has vanishing second partial
derivatives at `0`. -/
public lemma HasOrderAtLeast.eval_zero_pderiv_pderiv {k : ℕ} {p : MvPolynomial σ R} {i j : σ}
    (hk : 3 ≤ k) (hp : HasOrderAtLeast k p) :
    eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) = 0 :=
  (((hp.mono hk).pderiv j).pderiv i).eval_zero le_rfl

/-- Adding a remainder of order at least `k ≥ 1` does not change evaluation at the origin. -/
public lemma eval_zero_add_of_hasOrderAtLeast {k : ℕ} {f₀ rem : MvPolynomial σ R}
    (hk : 1 ≤ k) (hrem : HasOrderAtLeast k rem) : eval 0 (f₀ + rem) = eval 0 f₀ := by
  rw [map_add, hrem.eval_zero hk, add_zero]

/-- Adding a remainder of order at least `k ≥ 2` does not change first partial derivatives at the
origin. -/
public lemma eval_zero_pderiv_add_of_hasOrderAtLeast {k : ℕ} {f₀ rem : MvPolynomial σ R} {i : σ}
    (hk : 2 ≤ k) (hrem : HasOrderAtLeast k rem) :
    eval 0 (MvPolynomial.pderiv i (f₀ + rem)) = eval 0 (MvPolynomial.pderiv i f₀) := by
  rw [map_add, map_add, hrem.eval_zero_pderiv hk, add_zero]

/-- Adding a remainder of order at least `k ≥ 3` does not change second partial derivatives at the
origin. -/
public lemma eval_zero_pderiv_pderiv_add_of_hasOrderAtLeast {k : ℕ} {f₀ rem : MvPolynomial σ R}
    {i j : σ} (hk : 3 ≤ k) (hrem : HasOrderAtLeast k rem) :
    eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j (f₀ + rem))) =
      eval 0 (MvPolynomial.pderiv i (MvPolynomial.pderiv j f₀)) := by
  rw [map_add, map_add, map_add, hrem.eval_zero_pderiv_pderiv hk, add_zero]

private lemma hasOrderAtLeast_finset_sum {ι : Type*} (s : Finset ι) {k : ℕ}
    {f : ι → MvPolynomial σ R} (hf : ∀ x ∈ s, HasOrderAtLeast k (f x)) :
    HasOrderAtLeast k (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma hasOrderAtLeast_finset_prod {ι : Type*} (s : Finset ι) {k : ι → ℕ}
    {f : ι → MvPolynomial σ R} (hf : ∀ x ∈ s, HasOrderAtLeast (k x) (f x)) :
    HasOrderAtLeast (∑ x ∈ s, k x) (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Substitution stability of vanishing order at the origin: if `p` has order at least `k` and each
substituted polynomial `g i` has order at least `m`, then `aeval g p` has order at least `k * m`.
-/
public lemma HasOrderAtLeast.aeval_of_hasOrderAtLeast {τ S : Type*} [CommSemiring S] [Algebra R S]
    {k m : ℕ} {p : MvPolynomial σ R} {g : σ → MvPolynomial τ S}
    (hp : HasOrderAtLeast k p) (hg : ∀ i : σ, HasOrderAtLeast m (g i)) :
    HasOrderAtLeast (k * m) (aeval g p) := by
  rw [p.as_sum, map_sum]
  refine hasOrderAtLeast_finset_sum p.support fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
    IsScalarTower.algebraMap_apply R S (MvPolynomial τ S), MvPolynomial.algebraMap_eq,
    map_finsuppProd]
  simp only [map_pow, aeval_X]
  have hprod : HasOrderAtLeast (∑ i ∈ d.support, d i * m) (d.prod fun i e ↦ (g i) ^ e) := by
    rw [Finsupp.prod]
    exact hasOrderAtLeast_finset_prod d.support fun i _ ↦ (hg i).pow (d i)
  have hdeg : k * m ≤ ∑ i ∈ d.support, d i * m := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right m (hp d hd)
  exact (hprod.mono hdeg).C_mul (algebraMap R S (p.coeff d))

end VanishingOrder

/-! ### 2. Polynomial-Branch Pullback Divisibility and Contact Multiplicity Invariance -/

section BranchPullback

private lemma pow_dvd_aeval_of_hasOrderAtLeast {σ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {k : ℕ} {p : MvPolynomial σ R} {γ : σ → A} {q : A}
    (hp : HasOrderAtLeast k p) (hγ : ∀ i : σ, q ∣ γ i) :
    q ^ k ∣ aeval γ p := by
  rw [p.as_sum, map_sum]
  refine Finset.dvd_sum fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
  simp only [map_pow, aeval_X]
  refine dvd_mul_of_dvd_right ?_ _
  have hprod : q ^ d.degree ∣ d.prod fun i e ↦ (γ i) ^ e := by
    change q ^ (∑ i ∈ d.support, d i) ∣ ∏ i ∈ d.support, (γ i) ^ (d i)
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (hγ i) (d i)
  exact (pow_dvd_pow q (hp d hd)).trans hprod

section SemiringBranch

variable {σ R : Type*} [CommSemiring R]

/-- Pulling back a polynomial of vanishing order at least `k` along a branch `γ : σ → Polynomial R`
passing through the origin at `0` (`∀ i, X ∣ γ i`) yields a univariate polynomial divisible by
`X ^ k`. -/
public theorem pow_X_dvd_aeval_of_hasOrderAtLeast {k : ℕ} {p : MvPolynomial σ R}
    {γ : σ → Polynomial R} (hp : HasOrderAtLeast k p) (hγ : ∀ i : σ, Polynomial.X ∣ γ i) :
    Polynomial.X ^ k ∣ aeval γ p :=
  pow_dvd_aeval_of_hasOrderAtLeast hp hγ

/-- If `p` has vanishing order at least `k` at the origin and `∀ i, X ∣ γ i`, then all pullback
coefficients `(aeval γ p).coeff j` with `j < k` vanish. -/
public lemma coeff_aeval_eq_zero_of_hasOrderAtLeast {k j : ℕ} {p : MvPolynomial σ R}
    {γ : σ → Polynomial R} (hp : HasOrderAtLeast k p) (hγ : ∀ i : σ, Polynomial.X ∣ γ i)
    (hjk : j < k) : (aeval γ p).coeff j = 0 :=
  Polynomial.X_pow_dvd_iff.mp (pow_X_dvd_aeval_of_hasOrderAtLeast hp hγ) j hjk

/-- Adding a remainder `rem` of vanishing order at least `k` at the origin leaves all pullback
coefficients of degree `j < k` along a branch with `∀ i, X ∣ γ i` unchanged. -/
public lemma coeff_aeval_add_eq_of_hasOrderAtLeast {k j : ℕ} {f₀ rem : MvPolynomial σ R}
    {γ : σ → Polynomial R} (hrem : HasOrderAtLeast k rem) (hγ : ∀ i : σ, Polynomial.X ∣ γ i)
    (hjk : j < k) : (aeval γ (f₀ + rem)).coeff j = (aeval γ f₀).coeff j := by
  rw [map_add, Polynomial.coeff_add, coeff_aeval_eq_zero_of_hasOrderAtLeast hrem hγ hjk, add_zero]

/-- If `aeval γ f₀` has a nonzero degree-`m` coefficient and `rem` has vanishing order at least
`m + 1` at the origin along a branch with `∀ i, X ∣ γ i`, then `aeval γ (f₀ + rem) ≠ 0`. -/
public lemma aeval_add_ne_zero_of_coeff_ne_zero {m : ℕ} {f₀ rem : MvPolynomial σ R}
    {γ : σ → Polynomial R} (hrem : HasOrderAtLeast (m + 1) rem)
    (hγ : ∀ i : σ, Polynomial.X ∣ γ i) (hf₀ : (aeval γ f₀).coeff m ≠ 0) :
    aeval γ (f₀ + rem) ≠ 0 := by
  intro hzero
  have hcoeff := coeff_aeval_add_eq_of_hasOrderAtLeast (f₀ := f₀) hrem hγ (Nat.lt_succ_self m)
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact hf₀ hcoeff.symm

end SemiringBranch

section RingBranch

variable {σ R : Type*} [CommRing R]

/-- Pulling back a polynomial of vanishing order at least `k` along a branch `γ : σ → Polynomial R`
passing through the origin at `t₀` (`∀ i, (X - C t₀) ∣ γ i`) yields a univariate polynomial
divisible by `(X - C t₀) ^ k`. -/
public theorem pow_X_sub_C_dvd_aeval_of_hasOrderAtLeast {k : ℕ} {p : MvPolynomial σ R}
    {γ : σ → Polynomial R} {t₀ : R} (hp : HasOrderAtLeast k p)
    (hγ : ∀ i : σ, Polynomial.X - Polynomial.C t₀ ∣ γ i) :
    (Polynomial.X - Polynomial.C t₀) ^ k ∣ aeval γ p :=
  pow_dvd_aeval_of_hasOrderAtLeast hp hγ

/-- Over a commutative ring, if `q : Polynomial R` has vanishing coefficients below degree `m` and
a nonzero degree-`m` coefficient, then its root multiplicity at `0` equals `m`. -/
public theorem rootMultiplicity_zero_eq_of_coeff_eq_zero {m : ℕ} {q : Polynomial R}
    (hlow : ∀ j < m, q.coeff j = 0) (hm : q.coeff m ≠ 0) :
    Polynomial.rootMultiplicity 0 q = m := by
  have hq : q ≠ 0 := fun h ↦ hm (by rw [h, Polynomial.coeff_zero])
  have hdvd : (Polynomial.X - Polynomial.C (0 : R)) ^ m ∣ q := by
    rw [map_zero, sub_zero]
    exact Polynomial.X_pow_dvd_iff.mpr hlow
  have hndvd : ¬ (Polynomial.X - Polynomial.C (0 : R)) ^ (m + 1) ∣ q := by
    rw [map_zero, sub_zero]
    intro h
    exact hm (Polynomial.X_pow_dvd_iff.mp h m (Nat.lt_succ_self m))
  have hle : m ≤ Polynomial.rootMultiplicity 0 q :=
    (Polynomial.le_rootMultiplicity_iff hq).mpr hdvd
  have hlt : Polynomial.rootMultiplicity 0 q < m + 1 :=
    Nat.lt_of_not_ge fun hge ↦ hndvd ((Polynomial.le_rootMultiplicity_iff hq).mp hge)
  omega

/-- Over a commutative ring, if `aeval γ f₀` has vanishing coefficients below degree `m` and a
nonzero degree-`m` coefficient, then adding a remainder of vanishing order at least `m + 1` along a
branch with `∀ i, X ∣ γ i` preserves the root multiplicity `m` at `0`. -/
public theorem rootMultiplicity_zero_aeval_add_eq {m : ℕ} {f₀ rem : MvPolynomial σ R}
    {γ : σ → Polynomial R} (hrem : HasOrderAtLeast (m + 1) rem)
    (hγ : ∀ i : σ, Polynomial.X ∣ γ i) (hlow : ∀ j < m, (aeval γ f₀).coeff j = 0)
    (hm : (aeval γ f₀).coeff m ≠ 0) :
    Polynomial.rootMultiplicity 0 (aeval γ (f₀ + rem)) = m := by
  refine rootMultiplicity_zero_eq_of_coeff_eq_zero ?_ ?_
  · intro j hj
    rw [coeff_aeval_add_eq_of_hasOrderAtLeast hrem hγ (Nat.lt_succ_of_lt hj), hlow j hj]
  · rw [coeff_aeval_add_eq_of_hasOrderAtLeast hrem hγ (Nat.lt_succ_self m)]
    exact hm

/-- Contact multiplicity invariance along a polynomial branch through the origin: over a
commutative ring, if `aeval γ f₀ ≠ 0` has root multiplicity at `0` at most `m`, then adding a
remainder `rem` of vanishing order at least `m + 1` at the origin preserves both nonvanishing and
the exact root multiplicity at `0`. -/
public theorem rootMultiplicity_zero_aeval_add_eq_rootMultiplicity {m : ℕ}
    {f₀ rem : MvPolynomial σ R} {γ : σ → Polynomial R}
    (hrem : HasOrderAtLeast (m + 1) rem) (hγ : ∀ i : σ, Polynomial.X ∣ γ i)
    (hf₀ : aeval γ f₀ ≠ 0) (hmult : Polynomial.rootMultiplicity 0 (aeval γ f₀) ≤ m) :
    aeval γ (f₀ + rem) ≠ 0 ∧
      Polynomial.rootMultiplicity 0 (aeval γ (f₀ + rem)) =
        Polynomial.rootMultiplicity 0 (aeval γ f₀) := by
  set r := Polynomial.rootMultiplicity 0 (aeval γ f₀)
  have hdvd : Polynomial.X ^ r ∣ aeval γ f₀ := by
    have h := Polynomial.pow_rootMultiplicity_dvd (aeval γ f₀) 0
    rwa [map_zero, sub_zero] at h
  have hlow : ∀ j < r, (aeval γ f₀).coeff j = 0 := Polynomial.X_pow_dvd_iff.mp hdvd
  have hr_ne : (aeval γ f₀).coeff r ≠ 0 := by
    intro hr0
    have hdvd_succ : (Polynomial.X - Polynomial.C (0 : R)) ^ (r + 1) ∣ aeval γ f₀ := by
      rw [map_zero, sub_zero]
      refine Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ ?_
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact hlow j hlt
      · exact hr0
    have hle : r + 1 ≤ r := (Polynomial.le_rootMultiplicity_iff hf₀).mpr hdvd_succ
    omega
  have hrem' : HasOrderAtLeast (r + 1) rem := hrem.mono (Nat.succ_le_succ hmult)
  exact ⟨aeval_add_ne_zero_of_coeff_ne_zero hrem' hγ hr_ne,
    rootMultiplicity_zero_aeval_add_eq hrem' hγ hlow hr_ne⟩

end RingBranch

end BranchPullback

example :
    let f₀ : MvPolynomial (Fin 2) ℤ := X 0 ^ 2 + X 1 ^ 2
    let rem : MvPolynomial (Fin 2) ℤ := X 0 ^ 3 + X 1 ^ 3
    let γ : Fin 2 → Polynomial ℤ := ![Polynomial.X, Polynomial.X ^ 2]
    HasOrderAtLeast 3 rem ∧
      (∀ i : Fin 2, Polynomial.X ∣ γ i) ∧
      aeval γ f₀ ≠ 0 ∧
      Polynomial.rootMultiplicity 0 (aeval γ f₀) ≤ 2 ∧
      aeval γ (f₀ + rem) ≠ 0 ∧
      Polynomial.rootMultiplicity 0 (aeval γ (f₀ + rem)) =
        Polynomial.rootMultiplicity 0 (aeval γ f₀) := by
  intro f₀ rem γ
  have hX : ∀ i : Fin 2, HasOrderAtLeast 1 (X i : MvPolynomial (Fin 2) ℤ) := by
    intro i d hd
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd]
  have hrem : HasOrderAtLeast 3 rem :=
    ((hX 0).pow 3).add ((hX 1).pow 3)
  have hγ : ∀ i : Fin 2, Polynomial.X ∣ γ i := by
    intro i
    fin_cases i
    · exact dvd_refl _
    · exact dvd_pow_self _ (by norm_num)
  have haev : aeval γ f₀ = Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
    simp only [f₀, γ, map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hne : aeval γ f₀ ≠ 0 := by
    rw [haev]
    intro h
    have hc := congrArg (fun q : Polynomial ℤ ↦ q.coeff 2) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    norm_num at hc
  have hmult : Polynomial.rootMultiplicity 0 (aeval γ f₀) ≤ 2 := by
    have hrm : Polynomial.rootMultiplicity 0 (aeval γ f₀) = 2 := by
      refine rootMultiplicity_zero_eq_of_coeff_eq_zero ?_ ?_
      · intro j hj
        rw [haev]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        have h1 : j ≠ 2 := by omega
        have h2 : j ≠ 4 := by omega
        simp [h1, h2]
      · rw [haev]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        norm_num
    exact hrm.le
  exact ⟨hrem, hγ, hne, hmult,
    rootMultiplicity_zero_aeval_add_eq_rootMultiplicity hrem hγ hne hmult⟩

end PaperLib.MvPolynomial
