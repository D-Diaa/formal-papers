module

public import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction
public import PaperLib.RingTheory.EuclideanDomain.MotzkinSet
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Motzkin's Minimal Euclidean Function and Filtration on Univariate Polynomial Rings

This module evaluates Motzkin's minimal Euclidean function $\phi_{K[X]}$ and Motzkin's derived
filtration $(R_n(K[X]))_{n \in \mathbb{N}}$ on the univariate polynomial ring $K[X]$ over an
arbitrary field $K$, proving Motzkin's theorem that $\phi_{K[X]}$ coincides with polynomial degree:

- **Polynomial natural degree as a Euclidean function**: `Polynomial.natDegree` defines a Euclidean
  function on $K[X]$ (`PaperLib.EuclideanDomain.isEuclideanFunction_polynomial_natDegree`,
  `PaperLib.EuclideanDomain.exists_isEuclideanFunction_polynomial`), giving the upper bound
  $\phi_{K[X]}(p) \le \mathrm{natDegree}(p)$
  (`PaperLib.EuclideanDomain.minimalEuclideanFunction_polynomial_le_natDegree`).
- **Monomial division degree lower bound**: if dividing every polynomial $a \in K[X]$ by a nonzero
  divisor $b \in K[X] \setminus \{0\}$ leaves a remainder of degree strictly less than $n$, testing
  on $a = X^n$ forces $\deg(b) \le n$
  (`PaperLib.EuclideanDomain.degree_le_of_forall_div_mod_polynomial`), which inductively yields
  $\phi_{K[X]}(b) \le n \implies \deg(b) \le n$
  (`PaperLib.EuclideanDomain.degree_le_of_minimalEuclideanFunction_polynomial_le`).
- **Motzkin's degree and filtration formulas**: $\phi_{K[X]}(p) = \deg(p)$ in
  $\mathbb{N} \cup \{-\infty\}$ for all $p \in K[X] \setminus \{0\}$
  (`PaperLib.EuclideanDomain.minimalEuclideanFunction_polynomial_coe_eq_degree`),
  $\phi_{K[X]}(p) = \mathrm{natDegree}(p)$ for all $p \in K[X]$
  (`PaperLib.EuclideanDomain.minimalEuclideanFunction_polynomial_eq_natDegree_of_ne_zero`,
  `PaperLib.EuclideanDomain.minimalEuclideanFunction_polynomial_eq_natDegree`), and
  $R_n(K[X]) = \{p \in K[X] \mid \deg(p) < n\}$ for all $n \in \mathbb{N}$
  (`PaperLib.EuclideanDomain.mem_motzkinSet_polynomial_iff`).

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.EuclideanDomain.isEuclideanFunction_polynomial_natDegree`,
  `PaperLib.EuclideanDomain.exists_isEuclideanFunction_polynomial`: `Polynomial.natDegree` is a
  Euclidean function on $K[X]$ over any field $K$.
- `PaperLib.EuclideanDomain.minimalEuclideanFunction_polynomial_le_natDegree`: upper bound
  $\phi_{K[X]}(p) \le \mathrm{natDegree}(p)$.
- `PaperLib.EuclideanDomain.degree_le_of_forall_div_mod_polynomial`,
  `PaperLib.EuclideanDomain.degree_le_of_minimalEuclideanFunction_polynomial_le`: monomial division
  degree lower bound $\deg(b) \le n$ from bounded-degree remainders and from
  $\phi_{K[X]}(b) \le n$.
- `PaperLib.EuclideanDomain.minimalEuclideanFunction_polynomial_coe_eq_degree`,
  `PaperLib.EuclideanDomain.minimalEuclideanFunction_polynomial_eq_natDegree_of_ne_zero`,
  `PaperLib.EuclideanDomain.minimalEuclideanFunction_polynomial_eq_natDegree`: Motzkin's degree
  formula $\phi_{K[X]}(p) = \deg(p)$ for $p \ne 0$ and $\phi_{K[X]}(p) = \mathrm{natDegree}(p)$
  for all $p \in K[X]$.
- `PaperLib.EuclideanDomain.mem_motzkinSet_polynomial_iff`: exact characterization
  $p \in R_n(K[X]) \iff \deg(p) < n$.

## References

* [T. Motzkin, *The Euclidean algorithm*][MR32592] (1949), Bulletin of the American Mathematical
  Society 55, 1142--1146, doi:10.1090/s0002-9904-1949-09344-8, MR32592.
-/

public section

open EuclideanDomain (IsEuclideanFunction isEuclideanFunction_iff_forall
  minimalEuclideanFunction minimalEuclideanFunction_le minimalEuclideanFunction_le_iff
  minimalEuclideanFunction_zero motzkinSet mem_motzkinSet_zero_iff mem_motzkinSet_succ_iff
  div_add_mod)

namespace PaperLib.EuclideanDomain

private lemma withBot_lt_natCast_succ_iff (x : WithBot ℕ) (m : ℕ) :
    x < ((m + 1 : ℕ) : WithBot ℕ) ↔ x ≤ (m : WithBot ℕ) := by
  cases x with
  | bot => exact ⟨fun _ ↦ bot_le, fun _ ↦ WithBot.bot_lt_coe (m + 1)⟩
  | coe k => exact WithBot.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithBot.coe_le_coe.symm)

section NatDegreeEuclidean

open Polynomial

variable {K : Type*} [Field K]

/-- On the univariate polynomial ring $K[X]$ over a field $K$, the natural degree
`Polynomial.natDegree` is a Euclidean function. -/
theorem isEuclideanFunction_polynomial_natDegree :
    IsEuclideanFunction (fun p : K[X] ↦ p.natDegree) := by
  rw [isEuclideanFunction_iff_forall]
  intro a b hb
  refine ⟨a / b, a % b, ?_, ?_⟩
  · rw [mul_comm, div_add_mod]
  · rcases eq_or_ne (a % b) 0 with hr0 | hr0
    · exact Or.inl hr0
    · exact Or.inr (natDegree_lt_natDegree hr0 (degree_mod_lt a hb))

end NatDegreeEuclidean

section ExistsPolynomial

open Polynomial

/-- For any field $K$, the univariate polynomial ring $K[X]$ admits a Euclidean function. -/
theorem exists_isEuclideanFunction_polynomial (K : Type*) [Field K] :
    ∃ f : K[X] → ℕ, IsEuclideanFunction f :=
  ⟨fun p ↦ p.natDegree, isEuclideanFunction_polynomial_natDegree⟩

end ExistsPolynomial

section MinimalDegreeAndFiltration

open Polynomial

variable {K : Type*} [Field K]

/-- For every polynomial $p \in K[X]$ over a field $K$, Motzkin's minimal Euclidean function is
bounded above by the natural degree: $\phi_{K[X]}(p) \le \mathrm{natDegree}(p)$. -/
theorem minimalEuclideanFunction_polynomial_le_natDegree (p : K[X]) :
    minimalEuclideanFunction K[X] p ≤ p.natDegree :=
  minimalEuclideanFunction_le isEuclideanFunction_polynomial_natDegree p

/-- If a nonzero polynomial $b \in K[X] \setminus \{0\}$ over a field $K$ and $n \in \mathbb{N}$
have the property that every $a \in K[X]$ admits a decomposition $a = q b + r$ with
$\deg(r) < n$, then $\deg(b) \le n$. -/
theorem degree_le_of_forall_div_mod_polynomial {b : K[X]} (hb : b ≠ 0) (n : ℕ)
    (hdiv : ∀ a : K[X], ∃ q r : K[X], a = q * b + r ∧ r.degree < (n : WithBot ℕ)) :
    b.degree ≤ (n : WithBot ℕ) := by
  obtain ⟨q, r, hqr, hr⟩ := hdiv (X ^ n)
  have hq : q ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_add] at hqr
    rw [← hqr, degree_X_pow] at hr
    exact lt_irrefl _ hr
  have hqb : (q * b).degree = (n : WithBot ℕ) := by
    have hsub : q * b = X ^ n - r := eq_sub_of_add_eq hqr.symm
    have hr' : r.degree < ((X : K[X]) ^ n).degree := by rwa [degree_X_pow]
    rw [hsub, degree_sub_eq_left_of_degree_lt hr', degree_X_pow]
  rw [degree_mul, degree_eq_natDegree hq, degree_eq_natDegree hb, ← Nat.cast_add,
    Nat.cast_inj] at hqb
  rw [degree_eq_natDegree hb, Nat.cast_le]
  omega

/-- For any nonzero polynomial $b \in K[X] \setminus \{0\}$ over a field $K$ and any
$n \in \mathbb{N}$, $\phi_{K[X]}(b) \le n$ implies $\deg(b) \le n$. -/
theorem degree_le_of_minimalEuclideanFunction_polynomial_le (n : ℕ) {b : K[X]} (hb : b ≠ 0)
    (hle : minimalEuclideanFunction K[X] b ≤ n) : b.degree ≤ (n : WithBot ℕ) := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    rw [minimalEuclideanFunction_le_iff (exists_isEuclideanFunction_polynomial K) hb n] at hle
    refine degree_le_of_forall_div_mod_polynomial hb n fun a ↦ ?_
    obtain ⟨q, r, hqr, hr⟩ := hle a
    refine ⟨q, r, hqr, ?_⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [degree_zero]
      exact WithBot.bot_lt_coe n
    · have hrlt : minimalEuclideanFunction K[X] r < n := hr.resolve_left hr0
      exact (ih _ hrlt hr0 le_rfl).trans_lt (Nat.cast_lt.mpr hrlt)

/-- For every nonzero polynomial $p \in K[X] \setminus \{0\}$ over a field $K$, Motzkin's minimal
Euclidean function coincides with polynomial degree in $\mathbb{N} \cup \{-\infty\}$:
$(\phi_{K[X]}(p) : \mathrm{WithBot}\, \mathbb{N}) = \deg(p)$. -/
theorem minimalEuclideanFunction_polynomial_coe_eq_degree {p : K[X]} (hp : p ≠ 0) :
    (minimalEuclideanFunction K[X] p : WithBot ℕ) = p.degree := by
  refine le_antisymm ?_ (degree_le_of_minimalEuclideanFunction_polynomial_le _ hp le_rfl)
  rw [degree_eq_natDegree hp, Nat.cast_le]
  exact minimalEuclideanFunction_polynomial_le_natDegree p

/-- For every nonzero polynomial $p \in K[X] \setminus \{0\}$ over a field $K$,
$\phi_{K[X]}(p) = \mathrm{natDegree}(p)$. -/
theorem minimalEuclideanFunction_polynomial_eq_natDegree_of_ne_zero {p : K[X]} (hp : p ≠ 0) :
    minimalEuclideanFunction K[X] p = p.natDegree := by
  apply (Nat.cast_inj (R := WithBot ℕ)).mp
  rw [minimalEuclideanFunction_polynomial_coe_eq_degree hp, degree_eq_natDegree hp]

/-- **Motzkin's Degree Formula on $K[X]$**: for every polynomial $p \in K[X]$ over a field $K$
(including $p = 0$), Motzkin's minimal Euclidean function equals the natural degree
$\phi_{K[X]}(p) = \mathrm{natDegree}(p)$. -/
@[simp]
theorem minimalEuclideanFunction_polynomial_eq_natDegree (p : K[X]) :
    minimalEuclideanFunction K[X] p = p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [minimalEuclideanFunction_zero, natDegree_zero]
  · exact minimalEuclideanFunction_polynomial_eq_natDegree_of_ne_zero hp

/-- **Motzkin's Filtration Formula on $K[X]$**: for every $n \in \mathbb{N}$ and every polynomial
$p \in K[X]$ over a field $K$, `p ∈ motzkinSet K[X] n` if and only if $\deg(p) < n$. -/
theorem mem_motzkinSet_polynomial_iff (n : ℕ) (p : K[X]) :
    p ∈ motzkinSet K[X] n ↔ p.degree < (n : WithBot ℕ) := by
  induction n generalizing p with
  | zero =>
    rw [mem_motzkinSet_zero_iff, Nat.cast_zero]
    refine ⟨?_, fun hlt ↦ ?_⟩
    · rintro rfl
      rw [degree_zero]
      exact WithBot.bot_lt_coe 0
    · by_contra hp
      exact not_le_of_gt hlt (zero_le_degree_iff.mpr hp)
  | succ m ih =>
    rw [mem_motzkinSet_succ_iff, withBot_lt_natCast_succ_iff]
    rcases eq_or_ne p 0 with rfl | hp
    · exact ⟨fun _ ↦ by rw [degree_zero]; exact bot_le, fun _ ↦ Or.inl rfl⟩
    · refine ⟨fun hdiv ↦ ?_, fun hle ↦ Or.inr fun a ↦ ?_⟩
      · refine degree_le_of_forall_div_mod_polynomial hp m fun a ↦ ?_
        obtain ⟨q, r, hr, ha⟩ := hdiv.resolve_left hp a
        exact ⟨q, r, ha, (ih r).mp hr⟩
      · refine ⟨a / p, a % p, ?_, ?_⟩
        · exact (ih (a % p)).mpr ((degree_mod_lt a hp).trans_le hle)
        · rw [mul_comm, div_add_mod]

end MinimalDegreeAndFiltration

section RatWitness

open Polynomial

-- Concrete sanity witnesses on `ℚ[X]`: $\phi_{\mathbb{Q}[X]}(X) = 1$, $X \in R_2(\mathbb{Q}[X])$,
-- and $X \notin R_1(\mathbb{Q}[X])$.
example : minimalEuclideanFunction ℚ[X] X = 1 := by
  rw [minimalEuclideanFunction_polynomial_eq_natDegree, natDegree_X]

example : (X : ℚ[X]) ∈ motzkinSet ℚ[X] 2 :=
  (mem_motzkinSet_polynomial_iff 2 (X : ℚ[X])).mpr <| by
    rw [degree_X]
    exact WithBot.coe_lt_coe.mpr (by decide)

example : (X : ℚ[X]) ∉ motzkinSet ℚ[X] 1 := by
  rw [mem_motzkinSet_polynomial_iff, degree_X]
  exact not_lt_of_ge (le_refl (1 : WithBot ℕ))

end RatWitness

end PaperLib.EuclideanDomain
