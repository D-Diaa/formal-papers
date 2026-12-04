/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.WittVector.ArtinSchreierWitt

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced Artin–Schreier–Witt Defining Equations, Upper Breaks, and Genus Stability

For a prime $p$ and a commutative ring or field $k$ of characteristic $p$, a geometric
$\mathbb{Z}_p$-tower of the projective line $\mathbb{P}^1_k$ totally ramified at $\infty$ and
unramified over $\mathbb{A}^1_k$ admits a reduced Artin–Schreier–Witt defining equation
$$
  F(\mathbf{y}) - \mathbf{y} = f(X), \qquad
  f(X) = \sum_{i = 0}^{\infty} p^i \sum_{\substack{\ell \ge 1 \\ p \nmid \ell}}
    [a_{i, \ell}] [X]^\ell, \qquad
  f_i(X) = \sum_{\substack{\ell \ge 1 \\ p \nmid \ell}} a_{i, \ell} X^\ell \in k[X], \quad
  f_0 \neq 0,
$$
where every positive exponent in each polynomial $f_i$ is coprime to $p$ and the constant term
vanishes. By the Kosters–Wan ramification and Riemann–Hurwitz formulas, the Swan conductor
(largest upper ramification break at $\infty$) of a character of exact order $p^n$ ($n \ge 1$) and
the genus $g_n$ of the $n$-th layer curve satisfy
$$
  s_n = \max_{0 \le i < n} p^{n - 1 - i} \deg f_i \qquad (\deg 0 = -\infty), \qquad
  2 g_n = \sum_{r = 1}^n (p - 1) p^{r - 1} (s_r - 1).
$$

This module formalizes $p$-reduced polynomials, reduced Artin–Schreier–Witt defining equations,
finite Witt head truncations, infinite Witt evaluation in `WittVector p L` and Witt-to-`ℤ_[p]`
Frobenius traces over finite fields, the Kosters–Wan genus stability criterion (showing
equivalence of genus stability and ramification stability with $\lambda > 0$ and $\mu \le 0$),
unique attainment of the maximal normalized degree $\delta = \deg f_m / p^m$ under eventual
minimal break ratios, the stable break sequence $D_n = d p^{n - m - 1}$, and the explicit
Kosters–Wan corrigendum tower $f = \sum_{i \ge 0} p^i [X]^{2 p^i - 1}$ separating genus stability
from eventual minimal break ratios.

## Main definitions

* `WittVector.IsPReducedPoly`: polynomials with zero constant term supported on exponents not
  divisible by `p`.
* `WittVector.ReducedEquation`: reduced Artin–Schreier–Witt defining equations `(f_i)_{i ≥ 0}`
  with `f_0 ≠ 0` and each `f_i` `p`-reduced.
* `WittVector.ReducedEquation.truncateHead`, `WittVector.ReducedEquation.evalHeadWitt`,
  `WittVector.ReducedEquation.evalWitt`, `WittVector.wittFrobeniusTrace`: finite head truncation,
  convergent evaluation in `WittVector p L`, and canonical Witt Frobenius trace into `ℤ_[p]`.
* `WittVector.ReducedEquation.upperBreak`, `WittVector.ReducedEquation.twoMulGenus`,
  `WittVector.ReducedEquation.curveGenus`: Swan conductor sequence `s_n` and genus sequence `g_n`.
* `WittVector.ReducedEquation.IsGenusStable`, `WittVector.ReducedEquation.IsRamificationStable`,
  `WittVector.ReducedEquation.HasMinimalBreakRatios`,
  `WittVector.ReducedEquation.HasEventualMinimalBreakRatios`: geometric stability predicates.
* `WittVector.ReducedEquation.normalizedDegree`, `WittVector.ReducedEquation.maxNormalizedLevel`,
  `WittVector.ReducedEquation.maxLevelDegree`, `WittVector.ReducedEquation.maxNormalizedSlope`,
  `WittVector.ReducedEquation.stableBreak`: ramification parameters `m, d, δ, D_n`.
* `WittVector.kostersWanCorrigendumEquation`: explicit reduced tower `f_i(X) = X^{2 p^i - 1}`.

## Main results

* `WittVector.ReducedEquation.two_mul_curveGenus` and
  `WittVector.ReducedEquation.riemannHurwitz_conductor_formula`: integrality of `g_n` for all
  primes `p` (including `p = 2`) and the Riemann–Hurwitz conductor identity.
* `WittVector.ReducedEquation.isGenusStable_iff_isRamificationStable`: Kosters–Wan criterion
  equating genus stability with ramification stability `s_n = λ p^{n - 1} + μ` (`λ > 0`, `μ ≤ 0`).
* `WittVector.ReducedEquation.hasEventualMinimalBreakRatios_iff_existsUnique`: eventual minimal
  break ratios hold iff `deg f_i / p^i` attains a global maximum, attained at a unique level `m`.
* `WittVector.ReducedEquation.hasMinimalBreakRatios_iff_maxNormalizedLevel_eq_zero` and
  `WittVector.ReducedEquation.HasEventualMinimalBreakRatios.isGenusStable`: minimal break ratios
  from level `1` correspond to `m = 0`, and eventual minimal break ratios imply genus stability.
* `WittVector.isGenusStable_kostersWanCorrigendumEquation` and
  `WittVector.not_hasEventualMinimalBreakRatios_kostersWanCorrigendumEquation`: genus stability
  does not imply eventual minimal break ratios.

## References

* M. Kosters and D. Wan, *On the arithmetic of $\mathbb{Z}_p$-extensions*, preprint (2016).
* M. Kosters and D. Wan, *Genus growth in $\mathbb{Z}_p$-towers of function fields*, Proc. Amer.
  Math. Soc. 146 (2018), 1481–1494; *Corrigendum*, Proc. Amer. Math. Soc. 147 (2019), 5019–5021.
* M. Kosters and H. J. Zhu, *On slopes of $L$-functions of $\mathbb{Z}_p$-covers over the
  projective line*, J. Number Theory 187 (2018), 430–452, §3.
* C. Davis, D. Wan, and L. Xiao, *Newton slopes for Artin–Schreier–Witt towers*, Math. Ann. 364
  (2016), 1451–1468, doi:10.1007/s00208-015-1262-4.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics **67**, Springer-Verlag, New York,
  1979, doi:10.1007/978-1-4757-5673-9.

## Tags

Witt vectors, Artin-Schreier-Witt tower, Swan conductor, ramification breaks, genus stability
-/

public section

open scoped BigOperators Polynomial

namespace WittVector

section PReducedPolynomials

variable {p : ℕ} {k : Type*} [Semiring k]

/-- A polynomial `g ∈ k[X]` is `p`-reduced if its constant term is zero and every nonzero
coefficient occurs at an exponent not divisible by `p`. -/
@[expose] def IsPReducedPoly (p : ℕ) (g : k[X]) : Prop :=
  g.coeff 0 = 0 ∧ ∀ ℓ : ℕ, g.coeff ℓ ≠ 0 → ¬ p ∣ ℓ

/-- Unfolding equivalence for `WittVector.IsPReducedPoly`. -/
theorem isPReducedPoly_iff {g : k[X]} :
    IsPReducedPoly p g ↔ g.coeff 0 = 0 ∧ ∀ ℓ : ℕ, g.coeff ℓ ≠ 0 → ¬ p ∣ ℓ := Iff.rfl

/-- The zero polynomial is `p`-reduced. -/
@[simp]
theorem isPReducedPoly_zero (p : ℕ) : IsPReducedPoly p (0 : k[X]) :=
  ⟨by simp, fun ℓ h ↦ False.elim (h (by simp))⟩

/-- A monomial `a * X^ℓ` with `ℓ ≠ 0` and `¬ p ∣ ℓ` is `p`-reduced. -/
theorem isPReducedPoly_monomial {a : k} {ℓ : ℕ} (h0 : ℓ ≠ 0) (hp : ¬ p ∣ ℓ) :
    IsPReducedPoly p (Polynomial.monomial ℓ a) := by
  refine ⟨by simp [Polynomial.coeff_monomial, h0], fun m hm ↦ ?_⟩
  rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hm
  split_ifs at hm with heq
  · subst heq
    exact hp
  · exact False.elim (hm rfl)

/-- The sum of two `p`-reduced polynomials is `p`-reduced. -/
theorem IsPReducedPoly.add {g₁ g₂ : k[X]} (h₁ : IsPReducedPoly p g₁)
    (h₂ : IsPReducedPoly p g₂) :
    IsPReducedPoly p (g₁ + g₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun ℓ hne ↦ ?_⟩
  rw [Polynomial.coeff_add] at hne
  by_cases hc : g₁.coeff ℓ = 0
  · rw [hc, zero_add] at hne
    exact h₂.2 ℓ hne
  · exact h₁.2 ℓ hc

/-- The degree of a nonzero `p`-reduced polynomial is not divisible by `p`. -/
theorem IsPReducedPoly.not_dvd_natDegree {g : k[X]} (hg : IsPReducedPoly p g) (hne : g ≠ 0) :
    ¬ p ∣ g.natDegree :=
  hg.2 g.natDegree (by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne)

/-- Every nonzero `p`-reduced polynomial has degree at least `1`. -/
theorem IsPReducedPoly.one_le_natDegree {g : k[X]} (hg : IsPReducedPoly p g) (hne : g ≠ 0) :
    1 ≤ g.natDegree := by
  by_contra hlt
  have hdeg0 : g.natDegree = 0 := by omega
  apply hne
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hg.1, map_zero]

end PReducedPolynomials

section ReducedEquationDefs

/-- A reduced Artin–Schreier–Witt defining equation `f = (f_i)_{i ≥ 0}` over `k`: each `f_i ∈ k[X]`
is `p`-reduced and the initial polynomial `f_0` is nonzero. -/
@[ext]
structure ReducedEquation (p : ℕ) (k : Type*) [Semiring k] where
  /-- Level polynomials `f_i(X) ∈ k[X]` encoding Teichmüller coefficients at Witt weight `p^i`. -/
  levelPoly : ℕ → k[X]
  /-- Nonvanishing of the base Artin–Schreier polynomial `f_0`. -/
  levelPoly_zero_ne_zero : levelPoly 0 ≠ 0
  /-- Every level polynomial has zero constant term and exponents prime to `p`. -/
  isPReducedPoly_levelPoly : ∀ i : ℕ, IsPReducedPoly p (levelPoly i)

end ReducedEquationDefs

namespace ReducedEquation

section BasicTruncation

variable {p : ℕ} {k : Type*} [Semiring k]

/-- The base polynomial `f_0` of a reduced defining equation has degree at least `1`. -/
theorem one_le_natDegree_zero (f : ReducedEquation p k) :
    1 ≤ (f.levelPoly 0).natDegree :=
  (f.isPReducedPoly_levelPoly 0).one_le_natDegree f.levelPoly_zero_ne_zero

/-- The degree of the base polynomial `f_0` is not divisible by `p`. -/
theorem not_dvd_natDegree_zero (f : ReducedEquation p k) :
    ¬ p ∣ (f.levelPoly 0).natDegree :=
  (f.isPReducedPoly_levelPoly 0).not_dvd_natDegree f.levelPoly_zero_ne_zero

/-- Finite Witt head truncation `f^{< N}` retaining Witt levels `0 ≤ i < N` and setting levels
`i ≥ N` to `0`, for `N ≥ 1`. -/
@[expose] noncomputable def truncateHead (f : ReducedEquation p k) {N : ℕ} (hN : 1 ≤ N) :
    ReducedEquation p k where
  levelPoly i := if i < N then f.levelPoly i else 0
  levelPoly_zero_ne_zero := by
    have h0 : 0 < N := by omega
    simpa [h0] using f.levelPoly_zero_ne_zero
  isPReducedPoly_levelPoly i := by
    split_ifs
    · exact f.isPReducedPoly_levelPoly i
    · exact isPReducedPoly_zero p

/-- Level polynomial at index `i` of the finite Witt head truncation `f.truncateHead hN`. -/
@[simp]
theorem truncateHead_levelPoly (f : ReducedEquation p k) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    (f.truncateHead hN).levelPoly i = if i < N then f.levelPoly i else 0 := rfl

end BasicTruncation

section WittEvaluationAndTrace

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]

/-- Finite Witt-sum evaluation `∑_{i < N} p^i ∑_{ℓ} [φ(a_{i, ℓ})] [t]^ℓ ∈ WittVector p L` of the
first `N` Witt levels of `f` at `t ∈ L`. -/
@[expose] noncomputable def evalHeadWitt (f : ReducedEquation p k) {L : Type*} [CommRing L]
    (φ : k →+* L) (t : L) (N : ℕ) : WittVector p L :=
  ∑ i ∈ Finset.range N, (p : WittVector p L) ^ i *
    ∑ ℓ ∈ (f.levelPoly i).support,
      WittVector.teichmuller p (φ ((f.levelPoly i).coeff ℓ)) * (WittVector.teichmuller p t) ^ ℓ

/-- Unfolding equation for `WittVector.ReducedEquation.evalHeadWitt`. -/
theorem evalHeadWitt_def (f : ReducedEquation p k) {L : Type*} [CommRing L]
    (φ : k →+* L) (t : L) (N : ℕ) :
    f.evalHeadWitt φ t N =
      ∑ i ∈ Finset.range N, (p : WittVector p L) ^ i *
        ∑ ℓ ∈ (f.levelPoly i).support,
          WittVector.teichmuller p (φ ((f.levelPoly i).coeff ℓ)) *
            (WittVector.teichmuller p t) ^ ℓ := rfl

/-- Evaluating a finite Witt head sum at `0` yields `0`. -/
@[simp]
theorem evalHeadWitt_zero_arg (f : ReducedEquation p k) {L : Type*} [CommRing L]
    (φ : k →+* L) (N : ℕ) :
    f.evalHeadWitt φ 0 N = 0 := by
  rw [evalHeadWitt]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  suffices hsum : (∑ ℓ ∈ (f.levelPoly i).support,
      WittVector.teichmuller p (φ ((f.levelPoly i).coeff ℓ)) *
        (WittVector.teichmuller p (0 : L)) ^ ℓ) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  have hℓ0 : ℓ ≠ 0 := by
    intro h0
    subst h0
    exact Polynomial.mem_support_iff.mp hℓ (f.isPReducedPoly_levelPoly i).1
  rw [WittVector.teichmuller_zero, zero_pow hℓ0, mul_zero]

private lemma truncate_evalHeadWitt_eq_of_le (f : ReducedEquation p k) {L : Type*} [CommRing L]
    [CharP L p] (φ : k →+* L) (t : L) {n m : ℕ} (hnm : n ≤ m) :
    WittVector.truncate n (f.evalHeadWitt φ t m) =
      WittVector.truncate n (f.evalHeadWitt φ t n) := by
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ico] at hi2
    omega
  have hsplit : Finset.range m = (Finset.range n).disjUnion (Finset.Ico n m) hdisj := by
    ext i
    simp only [Finset.mem_range, Finset.mem_disjUnion, Finset.mem_Ico]
    omega
  rw [evalHeadWitt, hsplit, Finset.sum_disjUnion, map_add, ← evalHeadWitt]
  suffices htail : WittVector.truncate n (∑ i ∈ Finset.Ico n m, (p : WittVector p L) ^ i *
      ∑ ℓ ∈ (f.levelPoly i).support,
        WittVector.teichmuller p (φ ((f.levelPoly i).coeff ℓ)) *
          (WittVector.teichmuller p t) ^ ℓ) = 0 by
    rw [htail, add_zero]
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  have hi_eq : i = n + (i - n) := by omega
  rw [hi_eq, pow_add, mul_assoc, map_mul]
  have hp_zero : WittVector.truncate n ((p : WittVector p L) ^ n) = 0 := by
    rw [← Nat.cast_pow, map_natCast]
    exact TruncatedWittVector.natCast_pow_char_eq_zero p n L
  rw [hp_zero, zero_mul]

/-- Convergent infinite Witt evaluation `f(t) = ∑_{i ≥ 0} p^i ∑_ℓ [φ(a_{i, ℓ})] [t]^ℓ ∈ 𝕎 L`
over a commutative ring `L`, assembled from stabilized Witt coordinates (convergent in the Witt
topology when `[CharP L p]`). -/
@[expose] noncomputable def evalWitt (f : ReducedEquation p k) {L : Type*} [CommRing L]
    (φ : k →+* L) (t : L) : WittVector p L :=
  WittVector.mk p fun j ↦ (f.evalHeadWitt φ t (j + 1)).coeff j

/-- Unfolding equation for `WittVector.ReducedEquation.evalWitt`. -/
theorem evalWitt_def (f : ReducedEquation p k) {L : Type*} [CommRing L]
    (φ : k →+* L) (t : L) :
    f.evalWitt φ t = WittVector.mk p fun j ↦ (f.evalHeadWitt φ t (j + 1)).coeff j := rfl

/-- Truncating `f.evalWitt φ t` to length `n` agrees with truncating the `n`-level head sum. -/
@[simp]
theorem truncate_evalWitt (f : ReducedEquation p k) {L : Type*} [CommRing L] [CharP L p]
    (φ : k →+* L) (t : L) (n : ℕ) :
    WittVector.truncate n (f.evalWitt φ t) = WittVector.truncate n (f.evalHeadWitt φ t n) := by
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, evalWitt, WittVector.coeff_mk]
  have htr := truncate_evalHeadWitt_eq_of_le f φ t (n := j + 1) (m := n) (by omega)
  have hc := congrArg (fun w : TruncatedWittVector p (j + 1) L ↦ w.coeff ⟨j, by omega⟩) htr
  simpa only [WittVector.coeff_truncate] using hc.symm

/-- Evaluating `f` at `0` in `WittVector p L` yields `0`. -/
@[simp]
theorem evalWitt_zero (f : ReducedEquation p k) {L : Type*} [CommRing L]
    (φ : k →+* L) :
    f.evalWitt φ 0 = 0 := by
  ext j
  simp [evalWitt]

end WittEvaluationAndTrace

end ReducedEquation

section WittFrobeniusTrace

variable (p : ℕ) [Fact p.Prime]

private lemma coeff_frobenius_iterate_charP {L : Type*} [CommRing L] [CharP L p]
    (y : WittVector p L) (j d : ℕ) :
    ((WittVector.frobenius (p := p) (R := L))^[d] y).coeff j = (y.coeff j) ^ (p ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private lemma frobenius_iterate_add {L : Type*} [CommRing L] (h : ℕ) (x y : WittVector p L) :
    (WittVector.frobenius (p := p) (R := L))^[h] (x + y) =
      (WittVector.frobenius (p := p) (R := L))^[h] x +
        (WittVector.frobenius (p := p) (R := L))^[h] y := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih, map_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Canonical Witt Frobenius trace `Tr_{W(L)/ℤ_p} : W(L) →+ ℤ_[p]` for a finite field `L` of
characteristic `p` and cardinality `p ^ m` (`m ≥ 1`), mapping `y ∈ W(L)` to the unique `p`-adic
integer whose image in `W(L)` equals `∑_{h = 0}^{m - 1} F^h(y)`. -/
@[expose] noncomputable def wittFrobeniusTrace {L : Type*} [Field L] [Fintype L] [CharP L p]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card L = p ^ m) :
    WittVector p L →+ ℤ_[p] where
  toFun y :=
    (WittVector.padicIntEquivFrobeniusFixedSubring p L).symm
      ⟨∑ h ∈ Finset.range m, (WittVector.frobenius (p := p) (R := L))^[h] y, by
        rw [WittVector.mem_frobeniusFixedSubring_iff, map_sum]
        have hiter : (WittVector.frobenius (p := p) (R := L))^[m] y = y := by
          ext j
          rw [coeff_frobenius_iterate_charP p y j m, ← hcard, FiniteField.pow_card]
        have htele :
            (∑ h ∈ Finset.range m,
              WittVector.frobenius ((WittVector.frobenius (p := p) (R := L))^[h] y)) -
            (∑ h ∈ Finset.range m, (WittVector.frobenius (p := p) (R := L))^[h] y) =
            (WittVector.frobenius (p := p) (R := L))^[m] y - y := by
          have hfn : ∀ h : ℕ,
              WittVector.frobenius ((WittVector.frobenius (p := p) (R := L))^[h] y) =
                (WittVector.frobenius (p := p) (R := L))^[h + 1] y :=
            fun h ↦ (Function.iterate_succ_apply' _ h y).symm
          simp_rw [hfn]
          rw [← Finset.sum_sub_distrib,
            Finset.sum_range_sub (fun h ↦ (WittVector.frobenius (p := p) (R := L))^[h] y) m,
            Function.iterate_zero_apply]
        let _ := hm
        rw [sub_eq_zero.mp (htele.trans (sub_eq_zero.mpr hiter))]⟩
  map_zero' := by simp
  map_add' x y := by
    apply (WittVector.padicIntEquivFrobeniusFixedSubring p L).injective
    ext1
    simp only [map_add, RingEquiv.apply_symm_apply, Subring.coe_add, frobenius_iterate_add,
      Finset.sum_add_distrib]

/-- Unfolding characterization of `WittVector.wittFrobeniusTrace`: its image in `W(L)` under
`primeWittHom p L` equals the Witt-Frobenius orbit sum `∑_{h < m} F^h(y)`. -/
theorem primeWittHom_wittFrobeniusTrace {L : Type*} [Field L] [Fintype L] [CharP L p]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card L = p ^ m) (y : WittVector p L) :
    WittVector.primeWittHom p L (wittFrobeniusTrace p hm hcard y) =
      ∑ h ∈ Finset.range m, (WittVector.frobenius (p := p) (R := L))^[h] y := by
  rw [← WittVector.coe_padicIntEquivFrobeniusFixedSubring_apply]
  change (((WittVector.padicIntEquivFrobeniusFixedSubring p L)
    ((WittVector.padicIntEquivFrobeniusFixedSubring p L).symm _)) : WittVector p L) = _
  rw [RingEquiv.apply_symm_apply]

end WittFrobeniusTrace

namespace ReducedEquation

section BreaksAndGenus

variable {p : ℕ} {k : Type*} [Semiring k]

/-- Swan conductor (largest upper ramification break at `∞`) `s_n(f)` at character order `p^n`:
`max_{0 ≤ i < n} p^{n - 1 - i} deg f_i` (taking `0` at `n = 0`). Since `deg f_0 ≥ 1`, any zero
polynomial `f_i = 0` contributes `0` and never affects the positive maximum for `n ≥ 1`. -/
@[expose] def upperBreak (f : ReducedEquation p k) (n : ℕ) : ℕ :=
  (Finset.range n).sup (fun i ↦ p ^ (n - 1 - i) * (f.levelPoly i).natDegree)

/-- Unfolding equation for `WittVector.ReducedEquation.upperBreak`. -/
theorem upperBreak_def (f : ReducedEquation p k) (n : ℕ) :
    f.upperBreak n =
      (Finset.range n).sup (fun i ↦ p ^ (n - 1 - i) * (f.levelPoly i).natDegree) := rfl

/-- The zeroth upper ramification break `s_0(f)` is `0`. -/
@[simp]
theorem upperBreak_zero (f : ReducedEquation p k) : f.upperBreak 0 = 0 := by
  simp [upperBreak]

/-- The first upper ramification break `s_1(f)` equals `deg f_0`. -/
@[simp]
theorem upperBreak_one (f : ReducedEquation p k) :
    f.upperBreak 1 = (f.levelPoly 0).natDegree := by
  simp [upperBreak]

/-- Exact single-step recursion `s_{n + 1} = max(p s_n, deg f_n)` for all `n ≥ 1`. -/
theorem upperBreak_succ (f : ReducedEquation p k) {n : ℕ} (hn : 1 ≤ n) :
    f.upperBreak (n + 1) = max (p * f.upperBreak n) (f.levelPoly n).natDegree := by
  rw [upperBreak, Finset.range_add_one, Finset.sup_insert, Nat.add_sub_cancel, Nat.sub_self,
    pow_zero, one_mul, max_comm]
  congr 1
  rw [upperBreak]
  apply le_antisymm
  · refine Finset.sup_le fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hexp : n - i = (n - 1 - i) + 1 := by omega
    rw [hexp, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left p
      (Finset.le_sup (f := fun j ↦ p ^ (n - 1 - j) * (f.levelPoly j).natDegree)
        (Finset.mem_range.mpr hi))
  · by_cases hp0 : p = 0
    · subst hp0
      simp
    · have hdist : p * (Finset.range n).sup
          (fun i ↦ p ^ (n - 1 - i) * (f.levelPoly i).natDegree) =
          (Finset.range n).sup (fun i ↦ p * (p ^ (n - 1 - i) * (f.levelPoly i).natDegree)) := by
        obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range n) ⟨0, Finset.mem_range.mpr
          (by omega)⟩ (fun i ↦ p ^ (n - 1 - i) * (f.levelPoly i).natDegree)
        rw [hsup]
        apply le_antisymm
        · exact Finset.le_sup (f := fun i ↦ p * (p ^ (n - 1 - i) * (f.levelPoly i).natDegree)) hm
        · refine Finset.sup_le fun i hi ↦ Nat.mul_le_mul_left p ?_
          rw [← hsup]
          exact Finset.le_sup (f := fun j ↦ p ^ (n - 1 - j) * (f.levelPoly j).natDegree) hi
      rw [hdist]
      refine Finset.sup_le fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hexp : (n - 1 - i) + 1 = n - i := by omega
      have hmul : p * (p ^ (n - 1 - i) * (f.levelPoly i).natDegree) =
          p ^ (n - i) * (f.levelPoly i).natDegree := by
        rw [← mul_assoc, ← pow_succ', hexp]
      rw [hmul]
      exact Finset.le_sup (f := fun j ↦ p ^ (n - j) * (f.levelPoly j).natDegree)
        (Finset.mem_range.mpr hi)

/-- Upper ramification break growth inequality `p * s_n ≤ s_{n + 1}` for `n ≥ 1`. -/
theorem mul_upperBreak_le_succ (f : ReducedEquation p k) {n : ℕ} (hn : 1 ≤ n) :
    p * f.upperBreak n ≤ f.upperBreak (n + 1) := by
  rw [upperBreak_succ f hn]
  exact le_max_left _ _

/-- Lower bound `p^{n - 1} deg f_0 ≤ s_n` for `n ≥ 1`. -/
theorem pow_mul_natDegree_zero_le_upperBreak (f : ReducedEquation p k) {n : ℕ} (hn : 1 ≤ n) :
    p ^ (n - 1) * (f.levelPoly 0).natDegree ≤ f.upperBreak n := by
  rw [upperBreak]
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  simpa using Finset.le_sup (f := fun i ↦ p ^ (n - 1 - i) * (f.levelPoly i).natDegree) h0

/-- Positivity `1 ≤ s_n` for all `n ≥ 1` when `p ≥ 1`. -/
theorem one_le_upperBreak (f : ReducedEquation p k) (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ f.upperBreak n := by
  have h1 : 1 ≤ p ^ (n - 1) * (f.levelPoly 0).natDegree :=
    Nat.mul_pos (Nat.pow_pos (by omega)) f.one_le_natDegree_zero
  exact le_trans h1 (f.pow_mul_natDegree_zero_le_upperBreak hn)

/-- Twice the genus `2 g_n = ∑_{r = 1}^n (p - 1) p^{r - 1} (s_r - 1)` of the `n`-th curve layer. -/
@[expose] def twoMulGenus (f : ReducedEquation p k) (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 n, (p - 1) * p ^ (r - 1) * (f.upperBreak r - 1)

/-- Unfolding equation for `WittVector.ReducedEquation.twoMulGenus`. -/
theorem twoMulGenus_def (f : ReducedEquation p k) (n : ℕ) :
    f.twoMulGenus n =
      ∑ r ∈ Finset.Icc 1 n, (p - 1) * p ^ (r - 1) * (f.upperBreak r - 1) := rfl

/-- Genus `g_n` of the `n`-th layer curve in the reduced Artin–Schreier–Witt tower. -/
@[expose] def curveGenus (f : ReducedEquation p k) (n : ℕ) : ℕ :=
  f.twoMulGenus n / 2

/-- Unfolding equation for `WittVector.ReducedEquation.curveGenus`. -/
theorem curveGenus_def (f : ReducedEquation p k) (n : ℕ) :
    f.curveGenus n = f.twoMulGenus n / 2 := rfl

/-- The base layer (`n = 0`, projective line) has genus `0`. -/
@[simp]
theorem curveGenus_zero (f : ReducedEquation p k) : f.curveGenus 0 = 0 := by
  simp [curveGenus, twoMulGenus]

/-- Exactness of division by `2` in the genus formula for every prime `p` (including `p = 2`):
`2 * g_n = ∑_{r = 1}^n (p - 1) p^{r - 1} (s_r - 1)`. -/
theorem two_mul_curveGenus (f : ReducedEquation p k) (hp : p.Prime) (n : ℕ) :
    2 * f.curveGenus n = f.twoMulGenus n := by
  rw [curveGenus]
  apply Nat.mul_div_cancel'
  rw [twoMulGenus]
  refine Finset.dvd_sum fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  rcases hp.eq_two_or_odd with rfl | hodd
  · by_cases hr1 : r = 1
    · subst hr1
      simp only [Nat.reduceSub, pow_zero, one_mul, upperBreak_one]
      have hnd := f.not_dvd_natDegree_zero
      omega
    · have hpow : 2 ∣ 2 ^ (r - 1) := dvd_pow_self 2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  · have h2p1 : 2 ∣ p - 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2p1 _) _

/-- Step recurrence for `twoMulGenus` from level `n` to `n + 1`. -/
theorem twoMulGenus_succ (f : ReducedEquation p k) (n : ℕ) :
    f.twoMulGenus (n + 1) =
      f.twoMulGenus n + (p - 1) * p ^ n * (f.upperBreak (n + 1) - 1) := by
  rw [twoMulGenus, Finset.sum_Icc_succ_top (by omega), ← twoMulGenus, Nat.add_sub_cancel]

/-- Conductor–discriminant / Riemann–Hurwitz form of the genus formula:
`2 g_n - 2 = -2 p^n + ∑_{r = 1}^n (p - 1) p^{r - 1} (s_r + 1)`. -/
theorem riemannHurwitz_conductor_formula (f : ReducedEquation p k) (hp : p.Prime) (n : ℕ) :
    2 * (f.curveGenus n : ℤ) - 2 =
      -2 * (p : ℤ) ^ n +
        ∑ r ∈ Finset.Icc 1 n,
          ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ (r - 1) * ((f.upperBreak r : ℤ) + 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [show 2 * (f.curveGenus n : ℤ) = (f.twoMulGenus n : ℤ) by
    exact_mod_cast f.two_mul_curveGenus hp n]
  induction n with
  | zero => simp [twoMulGenus]
  | succ n ih =>
    rw [twoMulGenus_succ, Nat.cast_add, Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    have hs1 : 1 ≤ f.upperBreak (n + 1) := f.one_le_upperBreak hp1 (by omega)
    have hsub : (((f.upperBreak (n + 1) - 1 : ℕ) : ℤ)) = (f.upperBreak (n + 1) : ℤ) - 1 :=
      Int.ofNat_sub hs1
    have hp_sub : (((p - 1 : ℕ) : ℤ)) = (p : ℤ) - 1 := Int.ofNat_sub hp1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hsub]
    have hterm :
        ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ n * ((f.upperBreak (n + 1) : ℤ) - 1) =
          ((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ n * ((f.upperBreak (n + 1) : ℤ) + 1) -
            2 * (p : ℤ) ^ (n + 1) + 2 * (p : ℤ) ^ n := by
      rw [hp_sub, pow_succ']
      ring
    linarith [ih, hterm]

end BreaksAndGenus

section GenusAndRamificationStability

variable {p : ℕ} {k : Type*} [Semiring k]

/-- Genus stability: there exist rational constants `c₂, c₁, c₀` such that
`g_n = c₂ p^{2 n} + c₁ p^n + c₀` for all sufficiently large `n`. -/
@[expose] def IsGenusStable (f : ReducedEquation p k) : Prop :=
  ∃ c₂ c₁ c₀ : ℚ, ∃ N ≥ 1, ∀ n ≥ N,
    (f.curveGenus n : ℚ) = c₂ * (p : ℚ) ^ (2 * n) + c₁ * (p : ℚ) ^ n + c₀

/-- Unfolding equivalence for `WittVector.ReducedEquation.IsGenusStable`. -/
theorem isGenusStable_iff (f : ReducedEquation p k) :
    f.IsGenusStable ↔
      ∃ c₂ c₁ c₀ : ℚ, ∃ N ≥ 1, ∀ n ≥ N,
        (f.curveGenus n : ℚ) = c₂ * (p : ℚ) ^ (2 * n) + c₁ * (p : ℚ) ^ n + c₀ := Iff.rfl

/-- Ramification stability: there exist rational constants `λ > 0` and `μ ≤ 0` such that
`s_n = λ p^{n - 1} + μ` for all sufficiently large `n`. -/
@[expose] def IsRamificationStable (f : ReducedEquation p k) : Prop :=
  ∃ lam mu : ℚ, 0 < lam ∧ mu ≤ 0 ∧ ∃ N ≥ 1, ∀ n ≥ N,
    (f.upperBreak n : ℚ) = lam * (p : ℚ) ^ (n - 1) + mu

/-- Unfolding equivalence for `WittVector.ReducedEquation.IsRamificationStable`. -/
theorem isRamificationStable_iff (f : ReducedEquation p k) :
    f.IsRamificationStable ↔
      ∃ lam mu : ℚ, 0 < lam ∧ mu ≤ 0 ∧ ∃ N ≥ 1, ∀ n ≥ N,
        (f.upperBreak n : ℚ) = lam * (p : ℚ) ^ (n - 1) + mu := Iff.rfl

private lemma two_mul_curveGenus_succ_rat (f : ReducedEquation p k) (hp : p.Prime) (m : ℕ) :
    2 * (f.curveGenus (m + 1) : ℚ) =
      2 * (f.curveGenus m : ℚ) +
        ((p : ℚ) - 1) * (p : ℚ) ^ m * ((f.upperBreak (m + 1) : ℚ) - 1) := by
  have hdiff_nat : 2 * f.curveGenus (m + 1) =
      2 * f.curveGenus m + (p - 1) * p ^ m * (f.upperBreak (m + 1) - 1) := by
    rw [f.two_mul_curveGenus hp (m + 1), f.two_mul_curveGenus hp m, twoMulGenus_succ]
  have hs1 : 1 ≤ f.upperBreak (m + 1) := f.one_le_upperBreak hp.one_le (by omega)
  have hq : (2 * f.curveGenus (m + 1) : ℚ) =
      (2 * f.curveGenus m + (p - 1) * p ^ m * (f.upperBreak (m + 1) - 1) : ℕ) := by
    exact_mod_cast hdiff_nat
  push_cast [Nat.cast_sub hp.one_le, Nat.cast_sub hs1] at hq
  exact hq

private lemma isRamificationStable_of_isGenusStable (f : ReducedEquation p k) (hp : p.Prime)
    (hgs : f.IsGenusStable) : f.IsRamificationStable := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    linarith
  rcases hgs with ⟨c₂, c₁, c₀, N, hN, hg⟩
  set lam : ℚ := 2 * c₂ * ((p : ℚ) + 1)
  set mu : ℚ := 2 * c₁ + 1
  -- Step 1: Differentiate the quadratic-exponential genus law to obtain `s_{m+1} = λ p^m + μ`.
  have hform : ∀ m ≥ N, (f.upperBreak (m + 1) : ℚ) = lam * (p : ℚ) ^ m + mu := by
    intro m hm
    have hdiff_rat : 2 * ((f.curveGenus (m + 1) : ℚ) - (f.curveGenus m : ℚ)) =
        ((p : ℚ) - 1) * (p : ℚ) ^ m * ((f.upperBreak (m + 1) : ℚ) - 1) := by
      linarith [two_mul_curveGenus_succ_rat f hp m]
    rw [hg (m + 1) (by omega), hg m hm] at hdiff_rat
    have hpow2 : (p : ℚ) ^ (2 * (m + 1)) = (p : ℚ) ^ 2 * ((p : ℚ) ^ m * (p : ℚ) ^ m) := by
      rw [show 2 * (m + 1) = 2 + (m + m) by omega, pow_add, pow_add]
    have hpow2m : (p : ℚ) ^ (2 * m) = (p : ℚ) ^ m * (p : ℚ) ^ m := by
      rw [two_mul, pow_add]
    have hpow1 : (p : ℚ) ^ (m + 1) = (p : ℚ) * (p : ℚ) ^ m := pow_succ' (p : ℚ) m
    have hfac : ((p : ℚ) - 1) * (p : ℚ) ^ m * ((f.upperBreak (m + 1) : ℚ) - 1) =
        ((p : ℚ) - 1) * (p : ℚ) ^ m * (lam * (p : ℚ) ^ m + mu - 1) := by
      rw [← hdiff_rat, hpow2, hpow2m, hpow1]
      dsimp only [lam, mu]
      ring
    have hnz : ((p : ℚ) - 1) * (p : ℚ) ^ m ≠ 0 :=
      mul_ne_zero (ne_of_gt hp1_pos) (ne_of_gt (pow_pos hp_pos m))
    linarith [mul_left_cancel₀ hnz hfac]
  -- Step 2: Deduce `μ ≤ 0` from `p s_{N+1} ≤ s_{N+2}` and `λ > 0` from `s_{N+1} ≥ 1`.
  have hmu_nonpos : mu ≤ 0 := by
    have hstep : (p : ℚ) * (f.upperBreak (N + 1) : ℚ) ≤ (f.upperBreak (N + 2) : ℚ) := by
      exact_mod_cast f.mul_upperBreak_le_succ (by omega)
    rw [hform N le_rfl, hform (N + 1) (by omega), pow_succ'] at hstep
    exact nonpos_of_mul_nonpos_right (by linarith) hp1_pos
  have hlam_pos : 0 < lam := by
    have hs_pos : (1 : ℚ) ≤ (f.upperBreak (N + 1) : ℚ) := by
      exact_mod_cast f.one_le_upperBreak hp.one_le (by omega)
    rw [hform N le_rfl] at hs_pos
    exact (mul_pos_iff_of_pos_right (pow_pos hp_pos N)).mp (by linarith)
  refine ⟨lam, mu, hlam_pos, hmu_nonpos, N + 1, by omega, fun n hn ↦ ?_⟩
  have h1 := hform (n - 1) (by omega)
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h1

private lemma isGenusStable_of_isRamificationStable (f : ReducedEquation p k) (hp : p.Prime)
    (hrs : f.IsRamificationStable) : f.IsGenusStable := by
  rcases hrs with ⟨lam, mu, _, _, N, hN, hs⟩
  set c₂ : ℚ := lam / (2 * ((p : ℚ) + 1))
  set c₁ : ℚ := (mu - 1) / 2
  set c₀ : ℚ := (f.curveGenus N : ℚ) - (c₂ * (p : ℚ) ^ (2 * N) + c₁ * (p : ℚ) ^ N)
  refine ⟨c₂, c₁, c₀, N, hN, fun n hn ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = N + r := ⟨n - N, by omega⟩
  induction r with
  | zero =>
    simp only [add_zero, c₀]
    ring
  | succ r ih =>
    have hprev := ih (by omega)
    have hdiff_rat := two_mul_curveGenus_succ_rat f hp (N + r)
    rw [hs (N + r + 1) (by omega), Nat.add_sub_cancel, hprev] at hdiff_rat
    have hp_add_ne : (2 : ℚ) * ((p : ℚ) + 1) ≠ 0 := by positivity
    have hstep_poly :
        2 * (c₂ * (p : ℚ) ^ (2 * (N + (r + 1))) + c₁ * (p : ℚ) ^ (N + (r + 1)) + c₀) =
          2 * (c₂ * (p : ℚ) ^ (2 * (N + r)) + c₁ * (p : ℚ) ^ (N + r) + c₀) +
            ((p : ℚ) - 1) * (p : ℚ) ^ (N + r) * (lam * (p : ℚ) ^ (N + r) + mu - 1) := by
      have hp2a : (p : ℚ) ^ (2 * (N + (r + 1))) =
          (p : ℚ) ^ 2 * ((p : ℚ) ^ (N + r) * (p : ℚ) ^ (N + r)) := by
        rw [show 2 * (N + (r + 1)) = 2 + ((N + r) + (N + r)) by omega, pow_add, pow_add]
      have hp2b : (p : ℚ) ^ (2 * (N + r)) = (p : ℚ) ^ (N + r) * (p : ℚ) ^ (N + r) := by
        rw [two_mul, pow_add]
      have hp1a : (p : ℚ) ^ (N + (r + 1)) = (p : ℚ) * (p : ℚ) ^ (N + r) := by
        rw [← Nat.add_assoc, pow_succ']
      rw [hp2a, hp2b, hp1a]
      dsimp only [c₂, c₁]
      field_simp [hp_add_ne]
      ring
    have hdiff_rat' : 2 * (f.curveGenus (N + (r + 1)) : ℚ) =
        2 * (c₂ * (p : ℚ) ^ (2 * (N + r)) + c₁ * (p : ℚ) ^ (N + r) + c₀) +
          ((p : ℚ) - 1) * (p : ℚ) ^ (N + r) * (lam * (p : ℚ) ^ (N + r) + mu - 1) := by
      simpa only [Nat.add_assoc] using hdiff_rat
    linarith [hdiff_rat', hstep_poly]

/-- **Kosters–Wan genus stability criterion (with corrigendum)**: for any reduced defining Witt
equation `f`, genus stability is equivalent to ramification stability `s_n = λ p^{n - 1} + μ`
with rational `λ > 0` and `μ ≤ 0`. -/
theorem isGenusStable_iff_isRamificationStable (f : ReducedEquation p k) (hp : p.Prime) :
    f.IsGenusStable ↔ f.IsRamificationStable :=
  ⟨isRamificationStable_of_isGenusStable f hp, isGenusStable_of_isRamificationStable f hp⟩

end GenusAndRamificationStability

section MinimalBreakRatiosAndParameters

variable {p : ℕ} {k : Type*} [Semiring k]

/-- Minimal break ratios from the first level: `s_{n + 1} = p s_n` for all `n ≥ 1`. -/
@[expose] def HasMinimalBreakRatios (f : ReducedEquation p k) : Prop :=
  ∀ n ≥ 1, f.upperBreak (n + 1) = p * f.upperBreak n

/-- Unfolding equivalence for `WittVector.ReducedEquation.HasMinimalBreakRatios`. -/
theorem hasMinimalBreakRatios_iff (f : ReducedEquation p k) :
    f.HasMinimalBreakRatios ↔ ∀ n ≥ 1, f.upperBreak (n + 1) = p * f.upperBreak n := Iff.rfl

/-- Eventual minimal break ratios: `s_{n + 1} = p s_n` for all sufficiently large `n ≥ 1`. -/
@[expose] def HasEventualMinimalBreakRatios (f : ReducedEquation p k) : Prop :=
  ∃ n₀ ≥ 1, ∀ n ≥ n₀, f.upperBreak (n + 1) = p * f.upperBreak n

/-- Unfolding equivalence for `WittVector.ReducedEquation.HasEventualMinimalBreakRatios`. -/
theorem hasEventualMinimalBreakRatios_iff (f : ReducedEquation p k) :
    f.HasEventualMinimalBreakRatios ↔
      ∃ n₀ ≥ 1, ∀ n ≥ n₀, f.upperBreak (n + 1) = p * f.upperBreak n := Iff.rfl

/-- Minimal break ratios from level `1` imply eventual minimal break ratios. -/
theorem HasMinimalBreakRatios.eventual {f : ReducedEquation p k} (h : f.HasMinimalBreakRatios) :
    f.HasEventualMinimalBreakRatios :=
  ⟨1, le_rfl, h⟩

/-- Normalized degree `deg(f_i) / p^i ∈ ℚ` at Witt level `i` (equal to `0` when `f_i = 0`, which
lies strictly below `deg(f_0) / p^0 ≥ 1`). -/
@[expose] def normalizedDegree (f : ReducedEquation p k) (i : ℕ) : ℚ :=
  ((f.levelPoly i).natDegree : ℚ) / (p : ℚ) ^ i

/-- Unfolding equation for `WittVector.ReducedEquation.normalizedDegree`. -/
theorem normalizedDegree_def (f : ReducedEquation p k) (i : ℕ) :
    f.normalizedDegree i = ((f.levelPoly i).natDegree : ℚ) / (p : ℚ) ^ i := rfl

/-- The zeroth normalized degree satisfies `1 ≤ δ_0(f)`. -/
theorem one_le_normalizedDegree_zero (f : ReducedEquation p k) :
    (1 : ℚ) ≤ f.normalizedDegree 0 := by
  rw [normalizedDegree, pow_zero, div_one]
  exact_mod_cast f.one_le_natDegree_zero

/-- Distinct active Witt levels cannot have equal positive normalized degree because `p` does not
divide `deg f_j` for nonzero `f_j`. -/
theorem normalizedDegree_inj_of_pos (f : ReducedEquation p k) (hp : p.Prime) {i j : ℕ}
    (hpos : 0 < f.normalizedDegree i) (heq : f.normalizedDegree i = f.normalizedDegree j) :
    i = j := by
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hpos_j : 0 < f.normalizedDegree j := heq ▸ hpos
  have hlem : ∀ {a b : ℕ}, 0 < f.normalizedDegree a →
      f.normalizedDegree a = f.normalizedDegree b → a ≤ b → a = b := by
    intro a b ha h_ab hab
    have hne_a : (f.levelPoly a).natDegree ≠ 0 := by
      intro h0
      rw [normalizedDegree, h0, Nat.cast_zero, zero_div] at ha
      exact lt_irrefl 0 ha
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · exfalso
      have hmul : ((f.levelPoly b).natDegree : ℚ) =
          ((p ^ (b - a) * (f.levelPoly a).natDegree : ℕ) : ℚ) := by
        rw [normalizedDegree, normalizedDegree] at h_ab
        have hpa : (p : ℚ) ^ a ≠ 0 := ne_of_gt (pow_pos hp_pos a)
        have hpb : (p : ℚ) ^ b ≠ 0 := ne_of_gt (pow_pos hp_pos b)
        have hcross : ((f.levelPoly a).natDegree : ℚ) * (p : ℚ) ^ b =
            ((f.levelPoly b).natDegree : ℚ) * (p : ℚ) ^ a :=
          (div_eq_div_iff hpa hpb).mp h_ab
        have hsplit : (p : ℚ) ^ b = (p : ℚ) ^ (b - a) * (p : ℚ) ^ a := by
          rw [← pow_add, Nat.sub_add_cancel hab]
        rw [hsplit] at hcross
        have hcancel : ((f.levelPoly b).natDegree : ℚ) =
            (p : ℚ) ^ (b - a) * ((f.levelPoly a).natDegree : ℚ) :=
          mul_right_cancel₀ hpa (by linarith [hcross])
        rw [Nat.cast_mul, Nat.cast_pow]
        exact hcancel
      have hnat : (f.levelPoly b).natDegree = p ^ (b - a) * (f.levelPoly a).natDegree := by
        exact_mod_cast hmul
      have hfb_ne : f.levelPoly b ≠ 0 := by
        intro hz
        rw [hz, Polynomial.natDegree_zero] at hnat
        have : 0 < p ^ (b - a) * (f.levelPoly a).natDegree :=
          Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pos_of_ne_zero hne_a)
        omega
      have hdvd : p ∣ (f.levelPoly b).natDegree := by
        rw [hnat]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact (f.isPReducedPoly_levelPoly b).not_dvd_natDegree hfb_ne hdvd
  rcases le_total i j with hij | hji
  · exact hlem hpos heq hij
  · exact (hlem hpos_j heq.symm hji).symm

private lemma natCast_pow_sub_mul_eq_pow_mul_div {p : ℕ} (hp_pos : (0 : ℚ) < p)
    {M i d : ℕ} (hi : i ≤ M) :
    (((p ^ (M - i) * d : ℕ) : ℚ)) = (p : ℚ) ^ M * ((d : ℚ) / (p : ℚ) ^ i) := by
  have hpow : (p : ℚ) ^ M = (p : ℚ) ^ (M - i) * (p : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hpi : (p : ℚ) ^ i ≠ 0 := ne_of_gt (pow_pos hp_pos i)
  rw [Nat.cast_mul, Nat.cast_pow, hpow, mul_assoc, mul_div_cancel₀ _ hpi]

private lemma natCast_pow_sub_mul_div_pow {p : ℕ} (hp_pos : (0 : ℚ) < p)
    {M i d : ℕ} (hi : i ≤ M) :
    (((p ^ (M - i) * d : ℕ) : ℚ)) / (p : ℚ) ^ M = (d : ℚ) / (p : ℚ) ^ i := by
  have hpM : (p : ℚ) ^ M ≠ 0 := ne_of_gt (pow_pos hp_pos M)
  rw [natCast_pow_sub_mul_eq_pow_mul_div hp_pos hi, mul_div_cancel_left₀ _ hpM]

private lemma upperBreak_eq_of_forall_normalizedDegree_le (f : ReducedEquation p k) (hp : p.Prime)
    {m : ℕ} (hmax : ∀ i : ℕ, f.normalizedDegree i ≤ f.normalizedDegree m)
    {n : ℕ} (hnm : m < n) :
    f.upperBreak n = (f.levelPoly m).natDegree * p ^ (n - m - 1) := by
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  rw [upperBreak]
  apply le_antisymm
  · refine Finset.sup_le fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hle_q := hmax i
    rw [normalizedDegree, normalizedDegree] at hle_q
    have hmul_q : (((p ^ (n - 1 - i) * (f.levelPoly i).natDegree : ℕ) : ℚ)) ≤
        ((((f.levelPoly m).natDegree * p ^ (n - m - 1) : ℕ) : ℚ)) := by
      have h1 : (((p ^ (n - 1 - i) * (f.levelPoly i).natDegree : ℕ) : ℚ)) =
          (p : ℚ) ^ (n - 1) * (((f.levelPoly i).natDegree : ℚ) / (p : ℚ) ^ i) :=
        natCast_pow_sub_mul_eq_pow_mul_div hp_pos (M := n - 1) (by omega)
      have h2 : ((((f.levelPoly m).natDegree * p ^ (n - m - 1) : ℕ) : ℚ)) =
          (p : ℚ) ^ (n - 1) * (((f.levelPoly m).natDegree : ℚ) / (p : ℚ) ^ m) := by
        rw [mul_comm (f.levelPoly m).natDegree, show n - m - 1 = n - 1 - m by omega]
        exact natCast_pow_sub_mul_eq_pow_mul_div hp_pos (M := n - 1) (by omega)
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hle_q (le_of_lt (pow_pos hp_pos _))
    exact_mod_cast hmul_q
  · have hm_mem : m ∈ Finset.range n := Finset.mem_range.mpr hnm
    have heq : (f.levelPoly m).natDegree * p ^ (n - m - 1) =
        p ^ (n - 1 - m) * (f.levelPoly m).natDegree := by
      rw [mul_comm, show n - m - 1 = n - 1 - m by omega]
    rw [heq]
    exact Finset.le_sup (f := fun i ↦ p ^ (n - 1 - i) * (f.levelPoly i).natDegree) hm_mem

/-- **Attainment and uniqueness of the maximal normalized degree**: a reduced defining Witt
equation `f` has eventual minimal break ratios if and only if there exists a unique level `m`
maximizing `deg(f_i) / p^i` over all `i ≥ 0`. -/
theorem hasEventualMinimalBreakRatios_iff_existsUnique (f : ReducedEquation p k) (hp : p.Prime) :
    f.HasEventualMinimalBreakRatios ↔
      ∃! m : ℕ, ∀ i : ℕ, f.normalizedDegree i ≤ f.normalizedDegree m := by
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  constructor
  · rintro ⟨n₀, hn₀, hmin⟩
    have hconst : ∀ n ≥ n₀,
        (f.upperBreak n : ℚ) / (p : ℚ) ^ (n - 1) =
          (f.upperBreak n₀ : ℚ) / (p : ℚ) ^ (n₀ - 1) := by
      intro n hn
      obtain ⟨r, rfl⟩ : ∃ r, n = n₀ + r := ⟨n - n₀, by omega⟩
      induction r with
      | zero => simp
      | succ r ih =>
        rw [← Nat.add_assoc, hmin (n₀ + r) (by omega), Nat.cast_mul,
          show n₀ + r + 1 - 1 = (n₀ + r - 1) + 1 by omega, pow_succ',
          mul_div_mul_left _ _ (ne_of_gt hp_pos), ih (by omega)]
    obtain ⟨m, hm_mem, hm_sup⟩ := Finset.exists_mem_eq_sup (Finset.range n₀)
      ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun i ↦ p ^ (n₀ - 1 - i) * (f.levelPoly i).natDegree)
    rw [Finset.mem_range] at hm_mem
    have hm_val : f.normalizedDegree m = (f.upperBreak n₀ : ℚ) / (p : ℚ) ^ (n₀ - 1) := by
      rw [upperBreak, hm_sup, normalizedDegree]
      exact (natCast_pow_sub_mul_div_pow hp_pos (M := n₀ - 1) (by omega)).symm
    have hmax : ∀ i : ℕ, f.normalizedDegree i ≤ f.normalizedDegree m := by
      intro i
      set N : ℕ := max n₀ (i + 1)
      have hNn₀ : n₀ ≤ N := le_max_left _ _
      have hiN : i < N := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
      have hle_sup : p ^ (N - 1 - i) * (f.levelPoly i).natDegree ≤ f.upperBreak N :=
        Finset.le_sup (f := fun j ↦ p ^ (N - 1 - j) * (f.levelPoly j).natDegree)
          (Finset.mem_range.mpr hiN)
      have hle_q : (((p ^ (N - 1 - i) * (f.levelPoly i).natDegree : ℕ) : ℚ)) /
          (p : ℚ) ^ (N - 1) ≤ (f.upperBreak N : ℚ) / (p : ℚ) ^ (N - 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle_sup) (le_of_lt (pow_pos hp_pos _))
      have hlhs : (((p ^ (N - 1 - i) * (f.levelPoly i).natDegree : ℕ) : ℚ)) /
          (p : ℚ) ^ (N - 1) = f.normalizedDegree i := by
        rw [normalizedDegree]
        exact natCast_pow_sub_mul_div_pow hp_pos (M := N - 1) (by omega)
      rw [hlhs, hconst N hNn₀, ← hm_val] at hle_q
      exact hle_q
    refine ⟨m, hmax, fun m' hm' ↦ ?_⟩
    have heq : f.normalizedDegree m' = f.normalizedDegree m :=
      le_antisymm (hmax m') (hm' m)
    have hpos_m : 0 < f.normalizedDegree m :=
      lt_of_lt_of_le zero_lt_one (le_trans f.one_le_normalizedDegree_zero (hmax 0))
    exact f.normalizedDegree_inj_of_pos hp (heq.symm ▸ hpos_m) heq
  · rintro ⟨m, hm, _⟩
    refine ⟨m + 1, by omega, fun n hn ↦ ?_⟩
    rw [upperBreak_eq_of_forall_normalizedDegree_le f hp hm (by omega),
      upperBreak_eq_of_forall_normalizedDegree_le f hp hm (by omega),
      show n + 1 - m - 1 = (n - m - 1) + 1 by omega, pow_succ']
    ring

/-- Unique maximizing Witt level `m` such that `δ = deg(f_m) / p^m` maximizes `deg(f_i) / p^i`. -/
@[expose] noncomputable def maxNormalizedLevel (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) : ℕ :=
  ((f.hasEventualMinimalBreakRatios_iff_existsUnique hp).mp h).choose

/-- Uniqueness characterization of `maxNormalizedLevel`: `m' = f.maxNormalizedLevel hp h` iff `m'`
maximizes `f.normalizedDegree`. -/
theorem eq_maxNormalizedLevel_iff (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) (m' : ℕ) :
    m' = f.maxNormalizedLevel hp h ↔ ∀ i : ℕ, f.normalizedDegree i ≤ f.normalizedDegree m' := by
  have hex := (f.hasEventualMinimalBreakRatios_iff_existsUnique hp).mp h
  exact ⟨fun heq ↦ heq ▸ hex.choose_spec.1, fun hm' ↦ hex.choose_spec.2 m' hm'⟩

/-- Every Witt level `i` has normalized degree at most that at `f.maxNormalizedLevel hp h`. -/
theorem normalizedDegree_le_maxNormalizedLevel (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) (i : ℕ) :
    f.normalizedDegree i ≤ f.normalizedDegree (f.maxNormalizedLevel hp h) :=
  ((f.hasEventualMinimalBreakRatios_iff_existsUnique hp).mp h).choose_spec.1 i

/-- Degree `d = deg(f_m)` at the unique maximizing Witt level `m`. -/
@[expose] noncomputable def maxLevelDegree (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) : ℕ :=
  (f.levelPoly (f.maxNormalizedLevel hp h)).natDegree

/-- Unfolding equation for `WittVector.ReducedEquation.maxLevelDegree`. -/
theorem maxLevelDegree_def (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) :
    f.maxLevelDegree hp h = (f.levelPoly (f.maxNormalizedLevel hp h)).natDegree := rfl

/-- The degree at the maximizing Witt level is at least `1`. -/
theorem one_le_maxLevelDegree (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) :
    1 ≤ f.maxLevelDegree hp h := by
  have hpos : (0 : ℚ) < f.normalizedDegree (f.maxNormalizedLevel hp h) :=
    lt_of_lt_of_le zero_lt_one
      (le_trans f.one_le_normalizedDegree_zero (f.normalizedDegree_le_maxNormalizedLevel hp h 0))
  rw [normalizedDegree] at hpos
  have hd_pos : (0 : ℚ) < ((f.maxLevelDegree hp h : ℕ) : ℚ) :=
    (div_pos_iff_of_pos_right (pow_pos (Nat.cast_pos.mpr hp.pos) _)).mp hpos
  have hd_nat : 0 < f.maxLevelDegree hp h := by exact_mod_cast hd_pos
  omega

/-- The degree at the maximizing Witt level is not divisible by `p`. -/
theorem not_dvd_maxLevelDegree (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) :
    ¬ p ∣ f.maxLevelDegree hp h := by
  have hd1 := f.one_le_maxLevelDegree hp h
  have hne : f.levelPoly (f.maxNormalizedLevel hp h) ≠ 0 := by
    intro hz
    rw [maxLevelDegree, hz, Polynomial.natDegree_zero] at hd1
    omega
  exact (f.isPReducedPoly_levelPoly _).not_dvd_natDegree hne

/-- Attained maximal normalized degree `δ = d / p^m ∈ ℚ`. -/
@[expose] noncomputable def maxNormalizedSlope (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) : ℚ :=
  f.normalizedDegree (f.maxNormalizedLevel hp h)

/-- Unfolding equation for `WittVector.ReducedEquation.maxNormalizedSlope`. -/
theorem maxNormalizedSlope_def (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) :
    f.maxNormalizedSlope hp h = (f.maxLevelDegree hp h : ℚ) /
      (p : ℚ) ^ (f.maxNormalizedLevel hp h) := rfl

/-- The attained maximal normalized slope `δ` is strictly positive. -/
theorem maxNormalizedSlope_pos (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) :
    0 < f.maxNormalizedSlope hp h := by
  rw [maxNormalizedSlope_def]
  exact div_pos (Nat.cast_pos.mpr (by have := f.one_le_maxLevelDegree hp h; omega))
    (pow_pos (Nat.cast_pos.mpr hp.pos) _)

/-- Stable Swan conductor `D_n = d p^{n - m - 1}` for `n > m`. -/
@[expose] noncomputable def stableBreak (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) (n : ℕ) : ℕ :=
  f.maxLevelDegree hp h * p ^ (n - f.maxNormalizedLevel hp h - 1)

/-- Unfolding equation for `WittVector.ReducedEquation.stableBreak`. -/
theorem stableBreak_def (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) (n : ℕ) :
    f.stableBreak hp h n =
      f.maxLevelDegree hp h * p ^ (n - f.maxNormalizedLevel hp h - 1) := rfl

/-- For every `n > m`, the Swan conductor `s_n` equals the stable break `D_n = d p^{n - m - 1}`. -/
theorem upperBreak_eq_stableBreak (f : ReducedEquation p k) (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) {n : ℕ} (hn : f.maxNormalizedLevel hp h < n) :
    f.upperBreak n = f.stableBreak hp h n :=
  upperBreak_eq_of_forall_normalizedDegree_le f hp
    (f.normalizedDegree_le_maxNormalizedLevel hp h) hn

/-- Minimal break ratios from the first level hold if and only if eventual minimal break ratios
hold with maximizing level `m = 0`. -/
theorem hasMinimalBreakRatios_iff_maxNormalizedLevel_eq_zero (f : ReducedEquation p k)
    (hp : p.Prime) :
    f.HasMinimalBreakRatios ↔
      ∃ h : f.HasEventualMinimalBreakRatios, f.maxNormalizedLevel hp h = 0 := by
  constructor
  · intro hmin
    refine ⟨hmin.eventual, ?_⟩
    symm
    rw [eq_maxNormalizedLevel_iff]
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i _ =>
      have hs : f.upperBreak (i + 2) = p ^ (i + 1) * (f.levelPoly 0).natDegree := by
        clear * - hmin
        induction i with
        | zero =>
          rw [hmin 1 le_rfl, upperBreak_one, pow_one]
        | succ j ih =>
          rw [hmin (j + 2) (by omega), ih, ← mul_assoc, ← pow_succ']
      have hle : (f.levelPoly (i + 1)).natDegree ≤ f.upperBreak (i + 2) := by
        rw [upperBreak_succ f (by omega)]
        exact le_max_right _ _
      rw [hs] at hle
      rw [normalizedDegree, normalizedDegree, pow_zero, div_one]
      have hp_pos : (0 : ℚ) < (p : ℚ) ^ (i + 1) := pow_pos (Nat.cast_pos.mpr hp.pos) _
      rw [div_le_iff₀ hp_pos, mul_comm]
      exact_mod_cast hle
  · rintro ⟨h, hm0⟩ n hn
    have h1 : f.maxNormalizedLevel hp h < n := by omega
    have h2 : f.maxNormalizedLevel hp h < n + 1 := by omega
    rw [f.upperBreak_eq_stableBreak hp h h1, f.upperBreak_eq_stableBreak hp h h2,
      stableBreak, stableBreak]
    simp only [hm0, Nat.sub_zero]
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']
    ring

/-- Eventual minimal break ratios imply genus stability (with `μ = 0` in the ramification law). -/
theorem HasEventualMinimalBreakRatios.isGenusStable {f : ReducedEquation p k} (hp : p.Prime)
    (h : f.HasEventualMinimalBreakRatios) :
    f.IsGenusStable := by
  rw [f.isGenusStable_iff_isRamificationStable hp]
  refine ⟨f.maxNormalizedSlope hp h, 0, f.maxNormalizedSlope_pos hp h, le_rfl,
    f.maxNormalizedLevel hp h + 1, by omega, fun n hn ↦ ?_⟩
  rw [f.upperBreak_eq_stableBreak hp h (by omega), stableBreak, maxNormalizedSlope_def, add_zero,
    mul_comm (f.maxLevelDegree hp h),
    show n - f.maxNormalizedLevel hp h - 1 = (n - 1) - f.maxNormalizedLevel hp h by omega]
  exact (natCast_pow_sub_mul_eq_pow_mul_div (Nat.cast_pos.mpr hp.pos) (M := n - 1) (by omega)).trans
    (mul_comm _ _)

end MinimalBreakRatiosAndParameters

end ReducedEquation

section CorrigendumCounterexample

/-- Explicit reduced Artin–Schreier–Witt defining equation `f = ∑_{i ≥ 0} p^i [X]^{2 p^i - 1}`
over `ZMod p` from the Kosters–Wan corrigendum, whose normalized degrees `2 - p^{-i}` strictly
increase toward `2` without attaining a maximum. -/
@[expose] noncomputable def kostersWanCorrigendumEquation (p : ℕ) [hp : Fact p.Prime] :
    ReducedEquation p (ZMod p) where
  levelPoly i := Polynomial.monomial (2 * p ^ i - 1) 1
  levelPoly_zero_ne_zero := by
    simp
  isPReducedPoly_levelPoly i := by
    have hp2 : 2 ≤ p := hp.out.two_le
    have hpow : 1 ≤ p ^ i := Nat.pow_pos hp.out.pos
    apply isPReducedPoly_monomial (by omega)
    intro hdvd
    rcases i with _ | i
    · simp only [pow_zero, mul_one] at hdvd
      have := Nat.le_of_dvd zero_lt_one hdvd
      omega
    · have hp_dvd_two : p ∣ 2 * p ^ (i + 1) :=
        dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 2
      have h1 : 2 * p ^ (i + 1) = (2 * p ^ (i + 1) - 1) + 1 := by omega
      rw [h1] at hp_dvd_two
      have hdvd1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp hp_dvd_two
      have := Nat.le_of_dvd zero_lt_one hdvd1
      omega

private lemma corrigendum_break_identity {p r : ℕ} (hp : 1 ≤ p) :
    p * (2 * p ^ r - 1) + p = 2 * p ^ (r + 1) := by
  have hpr : 1 ≤ p ^ r := Nat.pow_pos hp
  calc p * (2 * p ^ r - 1) + p
      = p * ((2 * p ^ r - 1) + 1) := by rw [mul_add, mul_one]
    _ = p * (2 * p ^ r) := by rw [Nat.sub_add_cancel (by omega)]
    _ = 2 * p ^ (r + 1) := by rw [pow_succ']; ring

/-- Exact Swan conductor `s_n = 2 p^{n - 1} - 1` (`n ≥ 1`) for the Kosters–Wan corrigendum tower. -/
theorem upperBreak_kostersWanCorrigendumEquation (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) :
    (kostersWanCorrigendumEquation p).upperBreak n = 2 * p ^ (n - 1) - 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  induction r with
  | zero =>
    simp [kostersWanCorrigendumEquation]
  | succ r ih =>
    rw [ReducedEquation.upperBreak_succ _ (by omega), ih (by omega)]
    have hdeg : ((kostersWanCorrigendumEquation p).levelPoly (r + 1)).natDegree =
        2 * p ^ (r + 1) - 1 := by
      rw [kostersWanCorrigendumEquation]
      simp only [Polynomial.natDegree_monomial, one_ne_zero, ↓reduceIte]
    rw [hdeg, Nat.add_sub_cancel]
    have hle : p * (2 * p ^ r - 1) ≤ 2 * p ^ (r + 1) - 1 := by
      have hp_mul := corrigendum_break_identity (r := r) hp.out.pos
      omega
    exact max_eq_right hle

/-- The Kosters–Wan corrigendum tower is genus stable (with `λ = 2`, `μ = -1`). -/
theorem isGenusStable_kostersWanCorrigendumEquation (p : ℕ) [hp : Fact p.Prime] :
    (kostersWanCorrigendumEquation p).IsGenusStable := by
  rw [(kostersWanCorrigendumEquation p).isGenusStable_iff_isRamificationStable hp.out]
  refine ⟨2, -1, by norm_num, by norm_num, 1, le_rfl, fun n hn ↦ ?_⟩
  rw [upperBreak_kostersWanCorrigendumEquation p hn]
  have hge : 1 ≤ 2 * p ^ (n - 1) := by
    have := Nat.pow_pos (a := p) (n := n - 1) hp.out.pos
    omega
  rw [Nat.cast_sub hge]
  push_cast
  ring

/-- The Kosters–Wan corrigendum tower does not have eventual minimal break ratios. -/
theorem not_hasEventualMinimalBreakRatios_kostersWanCorrigendumEquation (p : ℕ)
    [hp : Fact p.Prime] :
    ¬ (kostersWanCorrigendumEquation p).HasEventualMinimalBreakRatios := by
  rintro ⟨n₀, hn₀, hmin⟩
  have h1 := hmin n₀ le_rfl
  rw [upperBreak_kostersWanCorrigendumEquation p (by omega),
    upperBreak_kostersWanCorrigendumEquation p hn₀] at h1
  have hp2 : 2 ≤ p := hp.out.two_le
  have hexp : n₀ + 1 - 1 = (n₀ - 1) + 1 := by omega
  rw [hexp] at h1
  have hcalc := corrigendum_break_identity (r := n₀ - 1) hp.out.pos
  have hpr1 : 1 ≤ p ^ ((n₀ - 1) + 1) := Nat.pow_pos hp.out.pos
  omega

end CorrigendumCounterexample

end WittVector
