/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Quadratic-Field Definite $\mathrm{U}(3)$ Polynomial Dimension and Trace Separation

Textbook-general quantitative theory for totally definite unitary groups $\mathrm{U}(3)$ over a
fixed imaginary quadratic field $E = \mathbb{Q}(\sqrt{-d})$ ($d$ an odd prime with
$d \equiv 3 \pmod 4$), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Data-Only Datum and Splitting Predicates**: `FixedQuadraticU3Datum` packages the discriminant
   prime $d$, principal congruence level $q_0$, cohomological weight $e$, genus mass $M_d$, and
   auxiliary split resultant prime $q$, with standalone predicates `IsFixedImagQuadPrime`,
   `IsSplitPrimeInImagQuad` (bridged to `legendreSym`), and `IsAdmissibleU3Datum`.
2. **Finite-Group $\mathrm{U}(3)$ Principal Congruence Index Bounds**: exact finite-group
   cardinalities `gl3FiniteCard` ($< p^9$ at split primes), `u3InertFiniteCard`
   ($p^9 < |\mathrm{U}_3(\mathbb{F}_p)| < 2 p^9$ at inert primes), and `u3RamifiedFiniteCard`
   ($< 2 d^9$ at ramified odd primes), lifted via prime-power Hensel kernels to global congruence
   index bounds $\le 2^k q_0^9$ when at most $k$ prime factors of $q_0$ are non-split.
3. **Weighted Siegel--Gross Mass, Weyl Dimension, and Polynomial Dimension Bound**:
   double-coset stabilizers, the weighted genus mass $\mathrm{Mass}(\Gamma, K) =
   \sum_{x \in X_K} |\Gamma_x|^{-1}$, the orbit--stabilizer change-of-level law
   $\mathrm{Mass}(\Gamma, K') = [K : K']\,\mathrm{Mass}(\Gamma, K)$, exact $\mathrm{U}(3)$ Weyl
   dimensions $\dim V_{(2e-2, e-1, 0)} = e^3$ and $\dim V_{(2e, e, 0)} = (e + 1)^3 \le 8 e^3$,
   and `definiteU3_principalCongruence_dim_le_poly` proving
   $\dim_{\mathbb{k}} M(\Gamma, K'; V_e) \le C_d \cdot q_0^9 \cdot e^3$ with $C_d$ independent
   of $q_0$ and $e$.
4. **Split-Prime Tempered Satake vs. Twisted Borel Eisenstein Trace Separation**:
   `definiteU3_satake_vs_eisenstein_trace_gap_gt_four` proves that for $e \ge 1$ and $q \ge 7$,
   every twisted Borel Eisenstein trace $u_0 q^{2e} + u_1 q^e + u_2$ ($|u_i| = 1$) and every
   tempered Satake trace $q^e(\alpha_0 + \alpha_1 + \alpha_2)$ ($|\alpha_i| = 1$) satisfy
   $4 < q^{2e} - 4 q^e - 1 \le |E_q - a_q| \le q^{2e} + 4 q^e + 1 < q^{3e}$, bridged to
   `SplitSatakeBound.IsRamanujanPure` and accompanied by `0`-binder realizations and drop-one
   sharpness counterexamples.

## References

* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. **123**, Princeton Univ. Press, 1990, ISBN 978-0-691-08587-6, MR1081540, Zbl 0724.11031.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, SMF, Paris, 2009, Ch. 9, ISBN 978-2-85629-264-8, MR2656025, Zbl 1192.11035.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117--290, MR2104361.
* T. Berger and K. Klosin, *On deformation rings of residually reducible Galois representations
  and $R = T$ theorems*, Math. Ann. **355** (2013), no. 2, 481--518, MR3010137.
-/

public section

noncomputable section

open scoped BigOperators
open Complex

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeDimension

/-! ### Section 1: Data-Only `FixedQuadraticU3Datum` and Splitting Predicates -/

section DatumAndSplitting

/-- Data-only parameter record of a fixed imaginary quadratic field $E = \mathbb{Q}(\sqrt{-d})$
definite $\mathrm{U}(3)$ problem: discriminant parameter $d$, principal congruence level $q_0$,
cohomological weight parameter $e$, level-one Siegel--Gross genus mass $M_d$, and auxiliary
split resultant prime $q$. -/
@[ext]
structure FixedQuadraticU3Param : Type where
  /-- Discriminant parameter $d$ for $E = \mathbb{Q}(\sqrt{-d})$. -/
  d : ℕ
  /-- Principal congruence level $q_0$. -/
  q₀ : ℕ
  /-- Cohomological weight parameter $e$. -/
  e : ℕ
  /-- Weighted Siegel--Gross genus mass $M_d = \mathrm{Mass}(\Gamma, K(1))$ at maximal level. -/
  genusMass : ℚ
  /-- Auxiliary split resultant prime $q$. -/
  q : ℕ

/-- Canonical public type abbreviation for `FixedQuadraticU3Param`. -/
abbrev FixedQuadraticU3Datum : Type := FixedQuadraticU3Param

/-- Predicate that $d$ is an odd prime with $d \equiv 3 \pmod 4$, so that
$\mathrm{disc}(\mathbb{Q}(\sqrt{-d})) = -d$. -/
@[expose]
def IsFixedImagQuadPrime (d : ℕ) : Prop :=
  d.Prime ∧ d % 4 = 3

/-- Every prime $d \equiv 3 \pmod 4$ is odd and satisfies $3 \le d$. -/
theorem odd_and_three_le_of_isFixedImagQuadPrime {d : ℕ} (hd : IsFixedImagQuadPrime d) :
    Odd d ∧ 3 ≤ d := by
  refine ⟨?_, ?_⟩
  · refine ⟨d / 2, ?_⟩
    have h4 : d % 4 = 3 := hd.2
    omega
  · have h2 : 2 ≤ d := hd.1.two_le
    have h4 : d % 4 = 3 := hd.2
    omega

/-- Splitting predicate for a rational prime $p$ in $E = \mathbb{Q}(\sqrt{-d})$ (with
$d \equiv 3 \pmod 4$): either $p = 2$ with $d \equiv 7 \pmod 8$, or $p$ is an odd prime coprime
to $d$ such that $-d$ is a square modulo $p$. -/
@[expose]
def IsSplitPrimeInImagQuad (d p : ℕ) : Prop :=
  p.Prime ∧ ((p = 2 ∧ d % 8 = 7) ∨ (¬ (p ∣ 2 * d) ∧ ∃ x : ZMod p, x ^ 2 = -(d : ZMod p)))

/-- Characterization of `IsSplitPrimeInImagQuad d 2`: the prime $2$ splits in
$\mathbb{Q}(\sqrt{-d})$ ($d \equiv 3 \pmod 4$) if and only if $d \equiv 7 \pmod 8$. -/
theorem isSplitPrimeInImagQuad_two_iff (d : ℕ) :
    IsSplitPrimeInImagQuad d 2 ↔ d % 8 = 7 := by
  constructor
  · rintro ⟨_, ⟨_, h8⟩ | ⟨hnd, _⟩⟩
    · exact h8
    · exact absurd (dvd_mul_right 2 d) hnd
  · intro h8
    exact ⟨Nat.prime_two, Or.inl ⟨rfl, h8⟩⟩

/-- Equivalence between `IsSplitPrimeInImagQuad d p` and the Legendre symbol condition
$\left(\frac{-d}{p}\right) = 1$ for an odd prime $p$ coprime to $d$. -/
theorem isSplitPrimeInImagQuad_iff_legendreSym (d p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsSplitPrimeInImagQuad d p ↔ legendreSym p (-(d : ℤ)) = 1 := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨_, ⟨h2, _⟩ | ⟨hnd, x, hx⟩⟩
    · exact absurd h2 hp2
    · have hnd_d : ¬ (p ∣ d) := fun h ↦ hnd (dvd_mul_of_dvd_right h 2)
      have hne0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero]
        intro h0
        exact hnd_d ((ZMod.natCast_eq_zero_iff d p).mp h0)
      have hsq : IsSquare ((-(d : ℤ) : ℤ) : ZMod p) := by
        refine ⟨x, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, ← sq, hx]
      exact (legendreSym.eq_one_iff p hne0).mpr hsq
  · intro hleg
    have hne0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hleg0 : legendreSym p (-(d : ℤ)) = 0 := (legendreSym.eq_zero_iff p _).mpr h0
      rw [hleg0] at hleg
      exact absurd hleg (by decide)
    have hnd_d : ¬ (p ∣ d) := by
      intro hdiv
      apply hne0
      rw [Int.cast_neg, Int.cast_natCast, (ZMod.natCast_eq_zero_iff d p).mpr hdiv, neg_zero]
    have hnd : ¬ (p ∣ 2 * d) := by
      intro hdiv
      rcases hp.dvd_mul.mp hdiv with h2 | hd'
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hnd_d hd'
    obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p hne0).mp hleg
    refine ⟨hp, Or.inr ⟨hnd, x, ?_⟩⟩
    rw [Int.cast_neg, Int.cast_natCast] at hx
    simpa [sq] using hx.symm

/-- Admissibility predicate for a `FixedQuadraticU3Datum`: odd prime $d \equiv 3 \pmod 4$,
positive principal level $q_0 \ge 1$, cohomological weight $e \ge 1$, positive genus mass
$M_d > 0$, and auxiliary split prime $q \ge 7$ coprime to $2 d q_0$. -/
@[expose]
def IsAdmissibleU3Datum (D : FixedQuadraticU3Datum) : Prop :=
  IsFixedImagQuadPrime D.d ∧ 1 ≤ D.q₀ ∧ 1 ≤ D.e ∧ 0 < D.genusMass ∧
    7 ≤ D.q ∧ IsSplitPrimeInImagQuad D.d D.q ∧ ¬ (D.q ∣ D.q₀)

/-- Every admissible `FixedQuadraticU3Datum` satisfies $3 \le d$, $1 \le q_0$, $1 \le e$,
$0 < M_d$, $7 \le q$, and $q$ prime. -/
theorem isAdmissibleU3Datum_bounds {D : FixedQuadraticU3Datum} (hD : IsAdmissibleU3Datum D) :
    3 ≤ D.d ∧ 1 ≤ D.q₀ ∧ 1 ≤ D.e ∧ 0 < D.genusMass ∧ 7 ≤ D.q ∧ D.q.Prime :=
  ⟨(odd_and_three_le_of_isFixedImagQuadPrime hD.1).2, hD.2.1, hD.2.2.1, hD.2.2.2.1,
    hD.2.2.2.2.1, hD.2.2.2.2.2.1.1⟩

end DatumAndSplitting

/-! ### Section 2: Finite-Group Principal Congruence Index Bounds for $\mathrm{U}(3)$ -/

section FiniteGroupCongruenceIndex

/-- Finite-group order $|\mathrm{GL}_3(\mathbb{F}_p)| = (p^3 - 1)(p^3 - p)(p^3 - p^2)$ at a split
prime $p$. -/
@[expose]
def gl3FiniteCard (p : ℕ) : ℕ :=
  (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2)

/-- Finite-group order $|\mathrm{U}_3(\mathbb{F}_p)| = p^3 (p + 1)(p^2 - 1)(p^3 + 1)$ at an inert
prime $p$. -/
@[expose]
def u3InertFiniteCard (p : ℕ) : ℕ :=
  p ^ 3 * (p + 1) * (p ^ 2 - 1) * (p ^ 3 + 1)

/-- Finite-group order $|\mathrm{U}_3(\mathcal{O}_E / (d))| = 2 d^7 (d^2 - 1)$ at a ramified odd
prime $d$ (combining $|O_3(\mathbb{F}_d)| = 2 d (d^2 - 1)$ with the $6$-dimensional symmetric
first congruence kernel). -/
@[expose]
def u3RamifiedFiniteCard (d : ℕ) : ℕ :=
  2 * d ^ 7 * (d ^ 2 - 1)

/-- At every integer $p \ge 2$, $0 < |\mathrm{GL}_3(\mathbb{F}_p)| < p^9$. -/
theorem gl3FiniteCard_pos_and_lt_pow_nine {p : ℕ} (hp : 2 ≤ p) :
    0 < gl3FiniteCard p ∧ gl3FiniteCard p < p ^ 9 := by
  have hp2 : p ^ 2 < p ^ 3 := by nlinarith
  have hp1 : p < p ^ 3 := by nlinarith
  have h1 : 1 ≤ p ^ 3 := by nlinarith
  have hpos : 0 < gl3FiniteCard p := by
    unfold gl3FiniteCard
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlt : gl3FiniteCard p < p ^ 9 := by
    unfold gl3FiniteCard
    have hp_pos : 0 < p := by omega
    have ha : p ^ 3 - 1 < p ^ 3 := Nat.sub_lt (pow_pos hp_pos 3) Nat.one_pos
    have hb : p ^ 3 - p ≤ p ^ 3 := Nat.sub_le _ _
    have hc : p ^ 3 - p ^ 2 ≤ p ^ 3 := Nat.sub_le _ _
    have h12 : (p ^ 3 - 1) * (p ^ 3 - p) < p ^ 3 * p ^ 3 :=
      Nat.mul_lt_mul_of_lt_of_le' ha hb (by omega)
    have hmul : (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) < p ^ 3 * p ^ 3 * p ^ 3 :=
      Nat.mul_lt_mul_of_lt_of_le' h12 hc (by omega)
    have h9 : p ^ 3 * p ^ 3 * p ^ 3 = p ^ 9 := by ring
    omega
  exact ⟨hpos, hlt⟩

/-- At every integer $p \ge 2$, the inert unitary group order strictly exceeds $p^9$ yet stays
strictly below $2 p^9$: $p^9 < |\mathrm{U}_3(\mathbb{F}_p)| < 2 p^9$. -/
theorem u3InertFiniteCard_bounds {p : ℕ} (hp : 2 ≤ p) :
    p ^ 9 < u3InertFiniteCard p ∧ u3InertFiniteCard p < 2 * p ^ 9 := by
  have hsq : 1 ≤ p ^ 2 := by nlinarith
  have hz : ((u3InertFiniteCard p : ℤ)) =
      (p : ℤ) ^ 9 + (p : ℤ) ^ 8 - (p : ℤ) ^ 7 + (p : ℤ) ^ 5 - (p : ℤ) ^ 4 - (p : ℤ) ^ 3 := by
    unfold u3InertFiniteCard
    push_cast [Nat.cast_sub hsq]
    ring
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hlow : (p : ℤ) ^ 9 < (u3InertFiniteCard p : ℤ) := by
    rw [hz]
    have h1 : (0 : ℤ) < (p : ℤ) ^ 7 * ((p : ℤ) - 1) :=
      mul_pos (pow_pos (by linarith : (0 : ℤ) < p) 7) (by linarith)
    have h2 : (0 : ℤ) < (p : ℤ) ^ 3 * ((p : ℤ) ^ 2 - (p : ℤ) - 1) := by
      have hq : (0 : ℤ) < (p : ℤ) ^ 2 - (p : ℤ) - 1 := by nlinarith
      exact mul_pos (pow_pos (by linarith : (0 : ℤ) < p) 3) hq
    linarith
  have hhigh : (u3InertFiniteCard p : ℤ) < 2 * (p : ℤ) ^ 9 := by
    rw [hz]
    have h1 : (0 : ℤ) < (p : ℤ) ^ 8 * ((p : ℤ) - 1) :=
      mul_pos (pow_pos (by linarith : (0 : ℤ) < p) 8) (by linarith)
    have h2 : (0 : ℤ) < (p : ℤ) ^ 5 * ((p : ℤ) ^ 2 - 1) :=
      mul_pos (pow_pos (by linarith : (0 : ℤ) < p) 5) (by nlinarith)
    have h3 : (0 : ℤ) < (p : ℤ) ^ 4 + (p : ℤ) ^ 3 := by positivity
    linarith
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩

/-- At every integer $d \ge 2$, $0 < |\mathrm{U}_3(\mathcal{O}_E / (d))| < 2 d^9$. -/
theorem u3RamifiedFiniteCard_pos_and_lt {d : ℕ} (hd : 2 ≤ d) :
    0 < u3RamifiedFiniteCard d ∧ u3RamifiedFiniteCard d < 2 * d ^ 9 := by
  have hsq : 1 < d ^ 2 := by nlinarith
  have hpos : 0 < u3RamifiedFiniteCard d := by
    unfold u3RamifiedFiniteCard
    exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by omega) 7)) (by omega)
  have hlt : u3RamifiedFiniteCard d < 2 * d ^ 9 := by
    unfold u3RamifiedFiniteCard
    have hd_pos : 0 < d := by omega
    have h1 : d ^ 2 - 1 < d ^ 2 := Nat.sub_lt (pow_pos hd_pos 2) Nat.one_pos
    have h2 : 2 * d ^ 7 * (d ^ 2 - 1) < 2 * d ^ 7 * d ^ 2 :=
      Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (by decide) (pow_pos hd_pos 7))
    have h9 : 2 * d ^ 7 * d ^ 2 = 2 * d ^ 9 := by ring
    omega
  exact ⟨hpos, hlt⟩

/-- Local principal congruence index $[K_p(1) : K_p(p^a)]$ on definite $\mathrm{U}(3)$
via Hensel lifting across the $9$-dimensional Lie algebra $\mathfrak{u}_3$. -/
@[expose]
def u3LocalCongruenceIndex (p a : ℕ) (isSplit isRam : Bool) : ℕ :=
  if a = 0 then 1
  else if isSplit then gl3FiniteCard p * p ^ (9 * (a - 1))
  else if isRam then u3RamifiedFiniteCard p * p ^ (9 * (a - 1))
  else u3InertFiniteCard p * p ^ (9 * (a - 1))

/-- Every local principal congruence index satisfies $[K_p(1) : K_p(p^a)] \le (p^a)^9$ at split
primes and $[K_p(1) : K_p(p^a)] \le 2 (p^a)^9$ at all primes $p \ge 2$. -/
theorem u3LocalCongruenceIndex_le {p a : ℕ} (hp : 2 ≤ p) (isSplit isRam : Bool) :
    u3LocalCongruenceIndex p a isSplit isRam ≤
      (if isSplit then 1 else 2) * (p ^ a) ^ 9 := by
  by_cases ha : a = 0
  · subst ha
    cases isSplit <;> simp [u3LocalCongruenceIndex]
  · have hpow : p ^ 9 * p ^ (9 * (a - 1)) = (p ^ a) ^ 9 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    cases isSplit
    · simp only [u3LocalCongruenceIndex, ha, ↓reduceIte, Bool.false_eq_true]
      cases isRam
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc
          u3InertFiniteCard p * p ^ (9 * (a - 1))
              ≤ (2 * p ^ 9) * p ^ (9 * (a - 1)) :=
                Nat.mul_le_mul_right _ (u3InertFiniteCard_bounds hp).2.le
          _ = 2 * (p ^ 9 * p ^ (9 * (a - 1))) := by ring
          _ = 2 * (p ^ a) ^ 9 := by rw [hpow]
      · simp only [↓reduceIte]
        calc
          u3RamifiedFiniteCard p * p ^ (9 * (a - 1))
              ≤ (2 * p ^ 9) * p ^ (9 * (a - 1)) :=
                Nat.mul_le_mul_right _ (u3RamifiedFiniteCard_pos_and_lt hp).2.le
          _ = 2 * (p ^ 9 * p ^ (9 * (a - 1))) := by ring
          _ = 2 * (p ^ a) ^ 9 := by rw [hpow]
    · simp only [u3LocalCongruenceIndex, ha, ↓reduceIte, one_mul]
      calc
        gl3FiniteCard p * p ^ (9 * (a - 1))
            ≤ p ^ 9 * p ^ (9 * (a - 1)) :=
              Nat.mul_le_mul_right _ (gl3FiniteCard_pos_and_lt_pow_nine hp).2.le
        _ = (p ^ a) ^ 9 := hpow

/-- Global product congruence index bound: over any finite set $S$ of primes $p \ge 2$ with
exponents $a_p$ and at most $k$ non-split primes in $S$,
$\prod_{p \in S} [K_p(1) : K_p(p^{a_p})] \le 2^k \bigl(\prod_{p \in S} p^{a_p}\bigr)^9$. -/
theorem u3GlobalCongruenceIndex_prod_le (S : Finset ℕ) (a : ℕ → ℕ)
    (isSplit isRam : ℕ → Bool) (hS : ∀ p ∈ S, 2 ≤ p)
    {k : ℕ} (hk : (S.filter (fun p ↦ !isSplit p)).card ≤ k) :
    (∏ p ∈ S, u3LocalCongruenceIndex p (a p) (isSplit p) (isRam p)) ≤
      2 ^ k * (∏ p ∈ S, p ^ a p) ^ 9 := by
  have h1 : (∏ p ∈ S, u3LocalCongruenceIndex p (a p) (isSplit p) (isRam p)) ≤
      ∏ p ∈ S, ((if isSplit p then 1 else 2) * (p ^ a p) ^ 9) :=
    Finset.prod_le_prod fun p hp ↦
      u3LocalCongruenceIndex_le (hS p hp) (isSplit p) (isRam p)
  rw [Finset.prod_mul_distrib] at h1
  have hpow9 : (∏ p ∈ S, (p ^ a p) ^ 9) = (∏ p ∈ S, p ^ a p) ^ 9 := by
    rw [Finset.prod_pow]
  rw [hpow9] at h1
  have h2 : (∏ p ∈ S, (if isSplit p then 1 else 2)) = 2 ^ (S.filter (fun p ↦ !isSplit p)).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p ↦ !isSplit p)]
    have hA : (∏ p ∈ S.filter (fun p ↦ !isSplit p), (if isSplit p then 1 else 2)) =
        2 ^ (S.filter (fun p ↦ !isSplit p)).card := by
      calc
        (∏ p ∈ S.filter (fun p ↦ !isSplit p), (if isSplit p then 1 else 2))
            = ∏ _p ∈ S.filter (fun p ↦ !isSplit p), (2 : ℕ) := by
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              have hsp : isSplit p = false := by
                simpa using (Finset.mem_filter.mp hp).2
              simp [hsp]
        _ = 2 ^ (S.filter (fun p ↦ !isSplit p)).card := by simp
    have hB : (∏ p ∈ S.filter (fun p ↦ ¬ (!isSplit p) = true),
        (if isSplit p then 1 else 2)) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hsp : isSplit p = true := by
        simpa using (Finset.mem_filter.mp hp).2
      simp [hsp]
    rw [hA, hB, mul_one]
  rw [h2] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))

end FiniteGroupCongruenceIndex

/-! ### Section 3: Weyl Dimension, Weighted Genus Mass, and Polynomial Dimension Bound -/

section MassAndDimension

/-- Weyl dimension formula for an irreducible algebraic representation of $\mathrm{U}(3)$ of
highest weight $(a, b, c) \in \mathbb{Z}^3$ ($a \ge b \ge c$). -/
@[expose]
def u3WeylDim (a b c : ℤ) : ℤ :=
  ((a - b + 1) * (b - c + 1) * (a - c + 2)) / 2

/-- Exact Weyl dimension for the shifted odd cohomological weight $(2e - 2, e - 1, 0)$:
$\dim V_{(2e-2, e-1, 0)} = e^3$. -/
theorem u3WeylDim_shifted_oddWeight (e : ℕ) :
    u3WeylDim (2 * (e : ℤ) - 2) ((e : ℤ) - 1) 0 = (e : ℤ) ^ 3 := by
  unfold u3WeylDim
  have h : ((2 * (e : ℤ) - 2 - ((e : ℤ) - 1) + 1) * ((e : ℤ) - 1 - 0 + 1) *
      (2 * (e : ℤ) - 2 - 0 + 2)) = 2 * (e : ℤ) ^ 3 := by ring
  rw [h, Int.mul_ediv_cancel_left _ (by decide)]

/-- Exact Weyl dimension for the odd cohomological weight $(2e, e, 0)$:
$\dim V_{(2e, e, 0)} = (e + 1)^3$. -/
theorem u3WeylDim_oddWeight (e : ℕ) :
    u3WeylDim (2 * (e : ℤ)) (e : ℤ) 0 = ((e : ℤ) + 1) ^ 3 := by
  unfold u3WeylDim
  have h : ((2 * (e : ℤ) - (e : ℤ) + 1) * ((e : ℤ) - 0 + 1) *
      (2 * (e : ℤ) - 0 + 2)) = 2 * ((e : ℤ) + 1) ^ 3 := by ring
  rw [h, Int.mul_ediv_cancel_left _ (by decide)]

/-- Cubic upper bound $\dim V_{(2e, e, 0)} = (e + 1)^3 \le 8 e^3$ for every $e \ge 1$. -/
theorem u3WeylDim_oddWeight_le_eight_mul_cube {e : ℕ} (he : 1 ≤ e) :
    u3WeylDim (2 * (e : ℤ)) (e : ℤ) 0 ≤ 8 * (e : ℤ) ^ 3 := by
  rw [u3WeylDim_oddWeight]
  have hez : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
  nlinarith [sq_nonneg ((e : ℤ) - 1)]

variable {G : Type*} [Group G]

/-- Double-coset equivalence relation $b \in \Gamma a K$ on a group $G$. -/
@[expose]
def DoubleCosetRel (Γ K : Subgroup G) (a b : G) : Prop :=
  ∃ γ ∈ Γ, ∃ k ∈ K, b = γ * a * k

/-- Setoid of double cosets $\Gamma \backslash G / K$. -/
@[expose]
def doubleCosetSetoid (Γ K : Subgroup G) : Setoid G where
  r := DoubleCosetRel Γ K
  iseqv :=
    { refl := fun a ↦ ⟨1, Γ.one_mem, 1, K.one_mem, by group⟩
      symm := fun ⟨γ, hγ, k, hk, h⟩ ↦
        ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K.inv_mem hk, by rw [h]; group⟩
      trans := fun ⟨γ₁, hγ₁, k₁, hk₁, h₁⟩ ⟨γ₂, hγ₂, k₂, hk₂, h₂⟩ ↦
        ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, k₁ * k₂, K.mul_mem hk₁ hk₂, by rw [h₂, h₁]; group⟩ }

/-- Relation characterization for `doubleCosetSetoid`. -/
@[simp]
theorem doubleCosetSetoid_r_iff (Γ K : Subgroup G) (a b : G) :
    (doubleCosetSetoid Γ K).r a b ↔ DoubleCosetRel Γ K a b :=
  Iff.rfl

/-- Double-coset space $\Gamma \backslash G / K$. -/
abbrev DoubleCosetSpace (Γ K : Subgroup G) : Type _ :=
  Quotient (doubleCosetSetoid Γ K)

/-- Quotient equality characterization in `DoubleCosetSpace`:
$[a] = [b] \iff b \in \Gamma a K$. -/
theorem doubleCosetSpace_mk_eq_iff (Γ K : Subgroup G) (a b : G) :
    (Quotient.mk (doubleCosetSetoid Γ K) a : DoubleCosetSpace Γ K) =
        Quotient.mk (doubleCosetSetoid Γ K) b ↔
      DoubleCosetRel Γ K a b :=
  Quotient.eq (r := doubleCosetSetoid Γ K)

/-- Arithmetic stabilizer subgroup $\Gamma_g = \Gamma \cap g K g^{-1} \le G$. -/
@[expose]
def arithStabilizer (Γ K : Subgroup G) (g : G) : Subgroup G :=
  Γ ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom

/-- Membership characterization
$\gamma \in \Gamma_g \iff \gamma \in \Gamma \land g^{-1}\gamma g \in K$. -/
theorem mem_arithStabilizer_iff (Γ K : Subgroup G) (g γ : G) :
    γ ∈ arithStabilizer Γ K g ↔ γ ∈ Γ ∧ g⁻¹ * γ * g ∈ K := by
  change γ ∈ Γ ∧ (MulAut.conj g⁻¹) γ ∈ K ↔ γ ∈ Γ ∧ g⁻¹ * γ * g ∈ K
  simp

/-- Monotonicity of arithmetic stabilizers along level shrinkage $K' \le K$:
$\Gamma_{g, K'} \le \Gamma_{g, K}$. -/
theorem arithStabilizer_mono {Γ K' K : Subgroup G} (hK : K' ≤ K) (g : G) :
    arithStabilizer Γ K' g ≤ arithStabilizer Γ K g := by
  intro γ hγ
  rw [mem_arithStabilizer_iff] at hγ ⊢
  exact ⟨hγ.1, hK hγ.2⟩

/-- Conjugation isomorphism $\Gamma_{g_1} \simeq^* \Gamma_{g_2}$ for double-coset equivalent
representatives $g_2 = \gamma_0 g_1 k_0$. -/
def arithStabilizerConjEquiv {Γ K : Subgroup G} {g₁ g₂ γ₀ k₀ : G}
    (hγ₀ : γ₀ ∈ Γ) (hk₀ : k₀ ∈ K) (h : g₂ = γ₀ * g₁ * k₀) :
    arithStabilizer Γ K g₁ ≃* arithStabilizer Γ K g₂ where
  toFun x := ⟨γ₀ * x.1 * γ₀⁻¹, by
    rw [mem_arithStabilizer_iff]
    have hx := (mem_arithStabilizer_iff Γ K g₁ x.1).mp x.2
    refine ⟨Γ.mul_mem (Γ.mul_mem hγ₀ hx.1) (Γ.inv_mem hγ₀), ?_⟩
    have heq : ∀ z : G, g₂⁻¹ * (γ₀ * z * γ₀⁻¹) * g₂ = k₀⁻¹ * (g₁⁻¹ * z * g₁) * k₀ := by
      intro z; rw [h]; group
    rw [heq x.1]
    exact K.mul_mem (K.mul_mem (K.inv_mem hk₀) hx.2) hk₀⟩
  invFun y := ⟨γ₀⁻¹ * y.1 * γ₀, by
    rw [mem_arithStabilizer_iff]
    have hy := (mem_arithStabilizer_iff Γ K g₂ y.1).mp y.2
    refine ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ₀) hy.1) hγ₀, ?_⟩
    have heq : ∀ z : G, g₁⁻¹ * (γ₀⁻¹ * z * γ₀) * g₁ = k₀ * (g₂⁻¹ * z * g₂) * k₀⁻¹ := by
      intro z; rw [h]; group
    rw [heq y.1]
    exact K.mul_mem (K.mul_mem hk₀ hy.2) (K.inv_mem hk₀)⟩
  left_inv x := Subtype.ext (by group)
  right_inv y := Subtype.ext (by group)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

/-- Well-defined stabilizer cardinality $|\Gamma_x|$ on a double coset
$x \in \Gamma \backslash G / K$. -/
def arithStabilizerCard (Γ K : Subgroup G) : DoubleCosetSpace Γ K → ℕ :=
  Quotient.lift (fun g ↦ Nat.card (arithStabilizer Γ K g)) fun _ _ ⟨_, hγ, _, hk, h⟩ ↦
    Nat.card_congr (arithStabilizerConjEquiv hγ hk h).toEquiv

/-- Evaluating `arithStabilizerCard` on a representative `g`. -/
@[simp]
theorem arithStabilizerCard_mk (Γ K : Subgroup G) (g : G) :
    arithStabilizerCard Γ K (Quotient.mk (doubleCosetSetoid Γ K) g) =
      Nat.card (arithStabilizer Γ K g) := by
  unfold arithStabilizerCard; rfl

/-- Positivity of `arithStabilizerCard` when every arithmetic stabilizer is finite. -/
theorem arithStabilizerCard_pos (Γ K : Subgroup G)
    (hfin : ∀ g : G, Finite (arithStabilizer Γ K g)) (x : DoubleCosetSpace Γ K) :
    0 < arithStabilizerCard Γ K x :=
  Quotient.inductionOn x fun g ↦ by
    have _ : Finite (arithStabilizer Γ K g) := hfin g
    have _ : Nonempty (arithStabilizer Γ K g) := ⟨1⟩
    rw [arithStabilizerCard_mk]
    exact Nat.card_pos

/-- Canonical change-of-level projection $\Gamma \backslash G / K' \twoheadrightarrow
\Gamma \backslash G / K$ for $K' \le K$. -/
def levelProj (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) :
    DoubleCosetSpace Γ K' → DoubleCosetSpace Γ K :=
  Quotient.lift (Quotient.mk (doubleCosetSetoid Γ K)) fun _ _ ⟨γ, hγ, k', hk', h⟩ ↦
    Quotient.sound ⟨γ, hγ, k', hK hk', h⟩

/-- Action of `levelProj` on a coset representative. -/
@[simp]
theorem levelProj_mk (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) (g : G) :
    levelProj Γ hK (Quotient.mk (doubleCosetSetoid Γ K') g) =
      Quotient.mk (doubleCosetSetoid Γ K) g := by
  unfold levelProj; rfl

/-- Monotonicity of stabilizer cardinalities along level shrinkage $K' \le K$:
$|\Gamma_{y, K'}| \le |\Gamma_{\pi(y), K}|$. -/
theorem arithStabilizerCard_le_of_le (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K)
    (hfin : ∀ g : G, Finite (arithStabilizer Γ K g)) (y : DoubleCosetSpace Γ K') :
    arithStabilizerCard Γ K' y ≤ arithStabilizerCard Γ K (levelProj Γ hK y) :=
  Quotient.inductionOn y fun g ↦ by
    have _ : Finite (arithStabilizer Γ K g) := hfin g
    rw [levelProj_mk, arithStabilizerCard_mk, arithStabilizerCard_mk]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion (arithStabilizer_mono hK g))
      (Subgroup.inclusion_injective _)

/-- Weighted Siegel--Gross genus mass $\mathrm{Mass}(\Gamma, K) =
\sum_{x \in \Gamma \backslash G / K} |\Gamma_x|^{-1} \in \mathbb{Q}$. -/
@[expose]
def weightedGenusMass (Γ K : Subgroup G) [Fintype (DoubleCosetSpace Γ K)] : ℚ :=
  ∑ x : DoubleCosetSpace Γ K, ((arithStabilizerCard Γ K x : ℚ)⁻¹)

private def cosetFiberMap (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) (g : G) :
    K ⧸ K'.subgroupOf K →
      {y : DoubleCosetSpace Γ K' // levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g} :=
  Quotient.lift
    (fun k : K ↦ ⟨Quotient.mk (doubleCosetSetoid Γ K') (g * k.1),
      (Quotient.sound (show DoubleCosetRel Γ K g (g * k.1) from
        ⟨1, Γ.one_mem, k.1, k.2, by rw [one_mul]⟩)).symm⟩)
    fun k₁ k₂ hrel ↦ Subtype.ext <| Quotient.sound
      (show DoubleCosetRel Γ K' (g * k₁.1) (g * k₂.1) from
        ⟨1, Γ.one_mem, k₁.1⁻¹ * k₂.1,
          (QuotientGroup.leftRel_apply (s := K'.subgroupOf K)).mp hrel, by group⟩)

private lemma cosetFiberMap_surjective (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K)
    (g : G) : Function.Surjective (cosetFiberMap Γ hK g) := by
  rintro ⟨y, hy⟩
  refine Quotient.inductionOn y (fun g' hy' ↦ ?_) hy
  obtain ⟨γ, hγ, k, hk, hEq⟩ := Quotient.exact hy'.symm
  refine ⟨QuotientGroup.mk ⟨k, hk⟩, Subtype.ext ?_⟩
  exact Quotient.sound (show DoubleCosetRel Γ K' (g * k) g' from
    ⟨γ, hγ, 1, K'.one_mem, by rw [mul_one, ← mul_assoc]; exact hEq⟩)

private lemma cosetFiberMap_fiber_card (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K) (g : G)
    (y : {y : DoubleCosetSpace Γ K' //
      levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g}) :
    Nat.card {q : K ⧸ K'.subgroupOf K // cosetFiberMap Γ hK g q = y} *
        arithStabilizerCard Γ K' y.1 =
      arithStabilizerCard Γ K (Quotient.mk (doubleCosetSetoid Γ K) g) := by
  obtain ⟨q₀, rfl⟩ := cosetFiberMap_surjective Γ hK g y
  refine QuotientGroup.induction_on q₀ fun k₀ ↦ ?_
  change Nat.card {q : K ⧸ K'.subgroupOf K //
      cosetFiberMap Γ hK g q = cosetFiberMap Γ hK g (QuotientGroup.mk k₀)} *
      Nat.card (arithStabilizer Γ K' (g * k₀.1)) =
    Nat.card (arithStabilizer Γ K g)
  let H : Subgroup (arithStabilizer Γ K g) :=
    (arithStabilizer Γ K' (g * k₀.1)).subgroupOf (arithStabilizer Γ K g)
  have hH_le : arithStabilizer Γ K' (g * k₀.1) ≤ arithStabilizer Γ K g := by
    intro γ hγ
    rw [mem_arithStabilizer_iff] at hγ ⊢
    refine ⟨hγ.1, ?_⟩
    have heq : g⁻¹ * γ * g = k₀.1 * ((g * k₀.1)⁻¹ * γ * (g * k₀.1)) * k₀.1⁻¹ := by group
    rw [heq]
    exact K.mul_mem (K.mul_mem k₀.2 (hK hγ.2)) (K.inv_mem k₀.2)
  have hH_card : Nat.card H = Nat.card (arithStabilizer Γ K' (g * k₀.1)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_le).toEquiv
  let e : arithStabilizer Γ K g ⧸ H ≃
      {q : K ⧸ K'.subgroupOf K //
        cosetFiberMap Γ hK g q = cosetFiberMap Γ hK g (QuotientGroup.mk k₀)} :=
    Equiv.ofBijective
      (Quotient.lift
        (fun γ : arithStabilizer Γ K g ↦
          let kγ : K := ⟨g⁻¹ * γ.1 * g, ((mem_arithStabilizer_iff Γ K g γ.1).mp γ.2).2⟩
          ⟨QuotientGroup.mk (kγ * k₀), Subtype.ext <| Quotient.sound
            ⟨γ.1⁻¹, Γ.inv_mem ((mem_arithStabilizer_iff Γ K g γ.1).mp γ.2).1,
              1, K'.one_mem, by change g * k₀.1 = γ.1⁻¹ * (g * (g⁻¹ * γ.1 * g * k₀.1)) * 1; group⟩⟩)
        fun γ₁ γ₂ hrel ↦ by
          have hmem : (γ₁⁻¹ * γ₂ : arithStabilizer Γ K g) ∈ H :=
            (QuotientGroup.leftRel_apply (s := H)).mp hrel
          have hmem' : (g * k₀.1)⁻¹ * (γ₁.1⁻¹ * γ₂.1) * (g * k₀.1) ∈ K' :=
            ((mem_arithStabilizer_iff Γ K' (g * k₀.1) _).mp hmem).2
          refine Subtype.ext (QuotientGroup.eq.mpr ?_)
          change (g⁻¹ * γ₁.1 * g * k₀.1)⁻¹ * (g⁻¹ * γ₂.1 * g * k₀.1) ∈ K'
          have heq : (g⁻¹ * γ₁.1 * g * k₀.1)⁻¹ * (g⁻¹ * γ₂.1 * g * k₀.1) =
              (g * k₀.1)⁻¹ * (γ₁.1⁻¹ * γ₂.1) * (g * k₀.1) := by group
          rw [heq]; exact hmem')
      ⟨fun a b hab ↦ QuotientGroup.induction_on a (fun γ₁ ↦ QuotientGroup.induction_on b fun γ₂ ↦ by
          intro hq
          have hq' := QuotientGroup.eq.mp (congrArg Subtype.val hq)
          apply QuotientGroup.eq.mpr
          change γ₁.1⁻¹ * γ₂.1 ∈ arithStabilizer Γ K' (g * k₀.1)
          rw [mem_arithStabilizer_iff]
          refine ⟨Γ.mul_mem (Γ.inv_mem ((mem_arithStabilizer_iff Γ K g γ₁.1).mp γ₁.2).1)
            ((mem_arithStabilizer_iff Γ K g γ₂.1).mp γ₂.2).1, ?_⟩
          have heq : (g * k₀.1)⁻¹ * (γ₁.1⁻¹ * γ₂.1) * (g * k₀.1) =
              (g⁻¹ * γ₁.1 * g * k₀.1)⁻¹ * (g⁻¹ * γ₂.1 * g * k₀.1) := by group
          rw [heq]; exact hq') hab,
        fun ⟨q, hq⟩ ↦ QuotientGroup.induction_on q (fun k hk ↦ by
          obtain ⟨γ, hγ, k', hk', hEq⟩ := Quotient.exact (congrArg Subtype.val hk)
          have hγ' : γ⁻¹ ∈ arithStabilizer Γ K g := by
            rw [mem_arithStabilizer_iff]
            refine ⟨Γ.inv_mem hγ, ?_⟩
            have h1 : γ⁻¹ * (g * k₀.1) = g * k.1 * k' := by rw [hEq]; group
            have heq : g⁻¹ * γ⁻¹ * g = k.1 * k' * k₀.1⁻¹ := by
              calc g⁻¹ * γ⁻¹ * g = g⁻¹ * (γ⁻¹ * (g * k₀.1)) * k₀.1⁻¹ := by group
                _ = g⁻¹ * (g * k.1 * k') * k₀.1⁻¹ := by rw [h1]
                _ = k.1 * k' * k₀.1⁻¹ := by group
            rw [heq]
            exact K.mul_mem (K.mul_mem k.2 (hK hk')) (K.inv_mem k₀.2)
          refine ⟨QuotientGroup.mk ⟨γ⁻¹, hγ'⟩, Subtype.ext (QuotientGroup.eq.mpr ?_)⟩
          change (g⁻¹ * γ⁻¹ * g * k₀.1)⁻¹ * k.1 ∈ K'
          have h1 : γ⁻¹ * (g * k₀.1) = g * k.1 * k' := by rw [hEq]; group
          have heq : (g⁻¹ * γ⁻¹ * g * k₀.1)⁻¹ * k.1 = k'⁻¹ := by
            have h2 : g⁻¹ * γ⁻¹ * g * k₀.1 = k.1 * k' := by
              calc g⁻¹ * γ⁻¹ * g * k₀.1 = g⁻¹ * (γ⁻¹ * (g * k₀.1)) := by group
                _ = g⁻¹ * (g * k.1 * k') := by rw [h1]
                _ = k.1 * k' := by group
            rw [h2]; group
          rw [heq]; exact K'.inv_mem hk') hq⟩
  rw [← Nat.card_congr e, ← hH_card]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup H |>.symm

private lemma finite_doubleCosetSpace_of_le (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K)
    (hidx : K'.relIndex K ≠ 0) [Finite (DoubleCosetSpace Γ K)] :
    Finite (DoubleCosetSpace Γ K') := by
  have _ : Finite (K ⧸ K'.subgroupOf K) :=
    Nat.finite_of_card_ne_zero (by simpa [Subgroup.relIndex, Subgroup.index] using hidx)
  have _ : ∀ x : DoubleCosetSpace Γ K,
      Finite {y : DoubleCosetSpace Γ K' // levelProj Γ hK y = x} :=
    fun x ↦ Quotient.inductionOn x fun g ↦
      Finite.of_surjective (cosetFiberMap Γ hK g) (cosetFiberMap_surjective Γ hK g)
  exact Finite.of_equiv
    (Σ x : DoubleCosetSpace Γ K, {y : DoubleCosetSpace Γ K' // levelProj Γ hK y = x})
    (Equiv.sigmaFiberEquiv (levelProj Γ hK))

/-- **Orbit--Stabilizer Weighted Mass Index Law**: for $K' \le K$ of finite index,
$\mathrm{Mass}(\Gamma, K') = [K : K'] \cdot \mathrm{Mass}(\Gamma, K)$. -/
theorem weightedGenusMass_level_index (Γ : Subgroup G) {K' K : Subgroup G} (hK : K' ≤ K)
    (hidx : K'.relIndex K ≠ 0) [Fintype (DoubleCosetSpace Γ K)] [Fintype (DoubleCosetSpace Γ K')]
    (hstab : ∀ g : G, Finite (arithStabilizer Γ K g)) :
    weightedGenusMass Γ K' = (K'.relIndex K : ℚ) * weightedGenusMass Γ K := by
  classical
  have hstab' : ∀ g : G, Finite (arithStabilizer Γ K' g) := fun g ↦
    Finite.of_injective (Subgroup.inclusion (arithStabilizer_mono hK g))
      (Subgroup.inclusion_injective _)
  have hfinQ : Finite (K ⧸ K'.subgroupOf K) :=
    Nat.finite_of_card_ne_zero (by simpa [Subgroup.relIndex, Subgroup.index] using hidx)
  have _ : Fintype (K ⧸ K'.subgroupOf K) := Fintype.ofFinite _
  have hfiber : ∀ x : DoubleCosetSpace Γ K,
      ∑ y ∈ Finset.univ.filter (fun y ↦ levelProj Γ hK y = x),
          ((arithStabilizerCard Γ K' y : ℚ)⁻¹) =
        (K'.relIndex K : ℚ) * ((arithStabilizerCard Γ K x : ℚ)⁻¹) := fun x ↦
    Quotient.inductionOn x fun g ↦ by
      have hcard_x_ne : (arithStabilizerCard Γ K (Quotient.mk (doubleCosetSetoid Γ K) g) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (arithStabilizerCard_pos Γ K hstab _).ne'
      have hsum_fibers :
          ∑ y : {y : DoubleCosetSpace Γ K' //
              levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g},
            (Nat.card {q : K ⧸ K'.subgroupOf K // cosetFiberMap Γ hK g q = y} : ℚ) =
          (K'.relIndex K : ℚ) := by
        have hnat :
            ∑ y : {y : DoubleCosetSpace Γ K' //
                levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g},
              Nat.card {q : K ⧸ K'.subgroupOf K // cosetFiberMap Γ hK g q = y} =
            Nat.card (K ⧸ K'.subgroupOf K) := by
          classical
          have hfw := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
            (f := cosetFiberMap Γ hK g) (fun _ _ ↦ Finset.mem_univ _)
          rw [Finset.card_univ] at hfw
          rw [Nat.card_eq_fintype_card, hfw]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        calc
          ∑ y : {y : DoubleCosetSpace Γ K' //
                levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g},
              (Nat.card {q : K ⧸ K'.subgroupOf K // cosetFiberMap Γ hK g q = y} : ℚ)
              = (Nat.card (K ⧸ K'.subgroupOf K) : ℚ) := by exact_mod_cast hnat
          _ = (K'.relIndex K : ℚ) := by simp [Subgroup.relIndex, Subgroup.index]
      have hterm : ∀ y : {y : DoubleCosetSpace Γ K' //
          levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g},
          ((arithStabilizerCard Γ K' y.1 : ℚ)⁻¹) =
            (Nat.card {q : K ⧸ K'.subgroupOf K // cosetFiberMap Γ hK g q = y} : ℚ) *
              ((arithStabilizerCard Γ K (Quotient.mk (doubleCosetSetoid Γ K) g) : ℚ)⁻¹) := by
        intro y
        have hy_ne : (arithStabilizerCard Γ K' y.1 : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (arithStabilizerCard_pos Γ K' hstab' y.1).ne'
        have hmul : (Nat.card {q : K ⧸ K'.subgroupOf K // cosetFiberMap Γ hK g q = y} : ℚ) *
            (arithStabilizerCard Γ K' y.1 : ℚ) =
            (arithStabilizerCard Γ K (Quotient.mk (doubleCosetSetoid Γ K) g) : ℚ) := by
          exact_mod_cast cosetFiberMap_fiber_card Γ hK g y
        field_simp [hy_ne, hcard_x_ne]
        linarith
      calc
        ∑ y ∈ Finset.univ.filter (fun y ↦ levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g),
            ((arithStabilizerCard Γ K' y : ℚ)⁻¹)
            = ∑ y : {y : DoubleCosetSpace Γ K' //
                levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g},
              ((arithStabilizerCard Γ K' y.1 : ℚ)⁻¹) :=
                Finset.sum_subtype _ (fun _ ↦ by simp)
                  (fun y ↦ ((arithStabilizerCard Γ K' y : ℚ)⁻¹))
        _ = ∑ y : {y : DoubleCosetSpace Γ K' //
                levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g},
              (Nat.card {q : K ⧸ K'.subgroupOf K // cosetFiberMap Γ hK g q = y} : ℚ) *
                ((arithStabilizerCard Γ K (Quotient.mk (doubleCosetSetoid Γ K) g) : ℚ)⁻¹) :=
              Finset.sum_congr rfl fun y _ ↦ hterm y
        _ = (∑ y : {y : DoubleCosetSpace Γ K' //
                levelProj Γ hK y = Quotient.mk (doubleCosetSetoid Γ K) g},
              (Nat.card {q : K ⧸ K'.subgroupOf K // cosetFiberMap Γ hK g q = y} : ℚ)) *
              ((arithStabilizerCard Γ K (Quotient.mk (doubleCosetSetoid Γ K) g) : ℚ)⁻¹) := by
                rw [Finset.sum_mul]
        _ = (K'.relIndex K : ℚ) *
              ((arithStabilizerCard Γ K (Quotient.mk (doubleCosetSetoid Γ K) g) : ℚ)⁻¹) := by
                rw [hsum_fibers]
  unfold weightedGenusMass
  rw [Finset.mul_sum]
  calc
    ∑ y : DoubleCosetSpace Γ K', ((arithStabilizerCard Γ K' y : ℚ)⁻¹)
        = ∑ x : DoubleCosetSpace Γ K,
            ∑ y ∈ Finset.univ.filter (fun y ↦ levelProj Γ hK y = x),
              ((arithStabilizerCard Γ K' y : ℚ)⁻¹) := by
            rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    _ = ∑ x : DoubleCosetSpace Γ K,
          (K'.relIndex K : ℚ) * ((arithStabilizerCard Γ K x : ℚ)⁻¹) :=
          Finset.sum_congr rfl fun x _ ↦ hfiber x

/-- Double-coset cardinality bound from weighted genus mass and an upper bound $S$ on
arithmetic stabilizer orders. -/
theorem card_doubleCosetSpace_le_of_mass (Γ K : Subgroup G) [Fintype (DoubleCosetSpace Γ K)]
    (hstab : ∀ g : G, Finite (arithStabilizer Γ K g)) {S : ℕ}
    (hS : ∀ x : DoubleCosetSpace Γ K, arithStabilizerCard Γ K x ≤ S) :
    (Fintype.card (DoubleCosetSpace Γ K) : ℚ) ≤ (S : ℚ) * weightedGenusMass Γ K := by
  unfold weightedGenusMass
  rw [Finset.mul_sum]
  have h1 : (Fintype.card (DoubleCosetSpace Γ K) : ℚ) = ∑ _x : DoubleCosetSpace Γ K, (1 : ℚ) := by
    simp
  rw [h1]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hpos : (0 : ℚ) < (arithStabilizerCard Γ K x : ℚ) := by
    exact_mod_cast arithStabilizerCard_pos Γ K hstab x
  have hle : (arithStabilizerCard Γ K x : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS x
  rw [le_mul_inv_iff₀ hpos, one_mul]
  exact hle

/-- Exact cardinality equality $|\Gamma \backslash G / K| = \mathrm{Mass}(\Gamma, K)$ at a neat
level (where every arithmetic stabilizer is trivial). -/
theorem card_doubleCosetSpace_eq_mass_of_neat (Γ K : Subgroup G) [Fintype (DoubleCosetSpace Γ K)]
    (hneat : ∀ x : DoubleCosetSpace Γ K, arithStabilizerCard Γ K x = 1) :
    (Fintype.card (DoubleCosetSpace Γ K) : ℚ) = weightedGenusMass Γ K := by
  unfold weightedGenusMass
  simp [hneat]

/-- Space of algebraic modular forms $M(\Gamma, K; V) = \{f : G \to V \mid
f(\gamma g k) = \rho(\gamma) f(g)\}$ as a `𝕜`-submodule of `G → V` (Gross 1999). -/
@[expose]
def algModFormSubmodule (Γ K : Subgroup G) {𝕜 V : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (ρ : Representation 𝕜 Γ V) : Submodule 𝕜 (G → V) where
  carrier := {f : G → V |
    (∀ g : G, ∀ k ∈ K, f (g * k) = f g) ∧ ∀ (γ : Γ) (g : G), f (γ.1 * g) = ρ γ (f g)}
  add_mem' := fun ⟨hk₁, hγ₁⟩ ⟨hk₂, hγ₂⟩ ↦
    ⟨fun g k hk ↦ by simp [hk₁ g k hk, hk₂ g k hk],
      fun γ g ↦ by simp [hγ₁ γ g, hγ₂ γ g]⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  smul_mem' := fun c _ ⟨hk, hγ⟩ ↦
    ⟨fun g k hk' ↦ by simp [hk g k hk'],
      fun γ g ↦ by simp [hγ γ g]⟩

/-- Membership characterization for `algModFormSubmodule`: $f \in M(\Gamma, K; V)$ if and only if
$f$ is right $K$-invariant and left $\Gamma$-equivariant under $\rho$. -/
theorem mem_algModFormSubmodule_iff (Γ K : Subgroup G) {𝕜 V : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (ρ : Representation 𝕜 Γ V) (f : G → V) :
    f ∈ algModFormSubmodule Γ K ρ ↔
      (∀ g : G, ∀ k ∈ K, f (g * k) = f g) ∧ ∀ (γ : Γ) (g : G), f (γ.1 * g) = ρ γ (f g) :=
  Iff.rfl

/-- Dimension upper bound $\dim_{\mathbb{k}} M(\Gamma, K; V) \le |\Gamma \backslash G / K| \cdot
\dim_{\mathbb{k}} V$ via evaluation on a complete set of double-coset representatives. -/
theorem finrank_algModFormSubmodule_le (Γ K : Subgroup G) [Fintype (DoubleCosetSpace Γ K)]
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 Γ V) :
    Module.finrank 𝕜 (algModFormSubmodule Γ K ρ) ≤
      Fintype.card (DoubleCosetSpace Γ K) * Module.finrank 𝕜 V := by
  let evalMap : algModFormSubmodule Γ K ρ →ₗ[𝕜] (DoubleCosetSpace Γ K → V) :=
    { toFun := fun f x ↦ f.1 (Quotient.out x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective evalMap := by
    intro f₁ f₂ hEq
    refine Subtype.ext (funext fun g ↦ ?_)
    let x : DoubleCosetSpace Γ K := Quotient.mk (doubleCosetSetoid Γ K) g
    have hrel : DoubleCosetRel Γ K (Quotient.out x) g :=
      Quotient.exact (Quotient.out_eq x)
    obtain ⟨γ, hγ, k, hk, hg⟩ := hrel
    have hpt : f₁.1 (Quotient.out x) = f₂.1 (Quotient.out x) := congrFun hEq x
    calc
      f₁.1 g = f₁.1 (γ * Quotient.out x * k) := by rw [hg]
      _ = f₁.1 (γ * Quotient.out x) := f₁.2.1 _ k hk
      _ = ρ ⟨γ, hγ⟩ (f₁.1 (Quotient.out x)) := f₁.2.2 ⟨γ, hγ⟩ (Quotient.out x)
      _ = ρ ⟨γ, hγ⟩ (f₂.1 (Quotient.out x)) := by rw [hpt]
      _ = f₂.1 (γ * Quotient.out x) := (f₂.2.2 ⟨γ, hγ⟩ (Quotient.out x)).symm
      _ = f₂.1 (γ * Quotient.out x * k) := (f₂.2.1 _ k hk).symm
      _ = f₂.1 g := by rw [← hg]
  calc
    Module.finrank 𝕜 (algModFormSubmodule Γ K ρ)
        ≤ Module.finrank 𝕜 (DoubleCosetSpace Γ K → V) :=
          LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card (DoubleCosetSpace Γ K) * Module.finrank 𝕜 V := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Fixed-quadratic-field polynomial dimension constant $C_d = 8 S_d \kappa_d M_d$, depending
exclusively on level-one invariants $(S_d, \kappa_d, M_d)$ and independent of $(q_0, e)$. -/
@[expose]
def fixedQuadDimConst (S_d κ_d : ℕ) (M_d : ℚ) : ℚ :=
  8 * (S_d : ℚ) * (κ_d : ℚ) * M_d

/-- Positivity of `fixedQuadDimConst` when $1 \le S_d$, $1 \le \kappa_d$, and $0 < M_d$. -/
theorem fixedQuadDimConst_pos {S_d κ_d : ℕ} {M_d : ℚ}
    (hS : 1 ≤ S_d) (hκ : 1 ≤ κ_d) (hM : 0 < M_d) :
    0 < fixedQuadDimConst S_d κ_d M_d := by
  unfold fixedQuadDimConst
  have hS' : (0 : ℚ) < S_d := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hκ' : (0 : ℚ) < κ_d := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  positivity

/-- **Fixed-Quadratic-Field Definite-$\mathrm{U}(3)$ Principal Congruence Polynomial Dimension
Bound**: for any `FixedQuadraticU3Datum` $D$ with $e \ge 1$ and $M_d = \mathrm{Mass}(\Gamma, K_1)$,
any principal congruence level $K' \le K_1$ with index $[K_1 : K'] \le \kappa_d q_0^9$ and
stabilizers bounded by $S_d$, and any coefficient representation $V$ of dimension at most
$\dim V_{(2e, e, 0)} = (e + 1)^3$,
$$
  \dim_{\mathbb{k}} M(\Gamma, K'; V) \le C_d \cdot q_0^9 \cdot e^3,
  \qquad C_d = 8 S_d \kappa_d M_d.
$$ -/
theorem definiteU3_principalCongruence_dim_le_poly
    (D : FixedQuadraticU3Datum) (he : 1 ≤ D.e)
    (Γ K₁ K' : Subgroup G) (hK : K' ≤ K₁) (hidx : K'.relIndex K₁ ≠ 0)
    [Fintype (DoubleCosetSpace Γ K₁)]
    (hstab : ∀ g : G, Finite (arithStabilizer Γ K₁ g))
    (hmass : weightedGenusMass Γ K₁ = D.genusMass)
    {S_d κ_d : ℕ}
    (hS : ∀ x : DoubleCosetSpace Γ K', arithStabilizerCard Γ K' x ≤ S_d)
    (hκ : (K'.relIndex K₁ : ℚ) ≤ (κ_d : ℚ) * (D.q₀ : ℚ) ^ 9)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 Γ V)
    (hdimV : (Module.finrank 𝕜 V : ℤ) ≤ u3WeylDim (2 * (D.e : ℤ)) (D.e : ℤ) 0) :
    (Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ) : ℚ) ≤
      fixedQuadDimConst S_d κ_d D.genusMass * (D.q₀ : ℚ) ^ 9 * (D.e : ℚ) ^ 3 := by
  have _ : Finite (DoubleCosetSpace Γ K') := finite_doubleCosetSpace_of_le Γ hK hidx
  have _ : Fintype (DoubleCosetSpace Γ K') := Fintype.ofFinite _
  have hstab' : ∀ g : G, Finite (arithStabilizer Γ K' g) := fun g ↦
    Finite.of_injective (Subgroup.inclusion (arithStabilizer_mono hK g))
      (Subgroup.inclusion_injective _)
  have hmass_nonneg : 0 ≤ D.genusMass := by
    rw [← hmass]
    unfold weightedGenusMass
    exact Finset.sum_nonneg fun x _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hfin_le : (Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ) : ℚ) ≤
      (Fintype.card (DoubleCosetSpace Γ K') : ℚ) * (Module.finrank 𝕜 V : ℚ) := by
    exact_mod_cast finrank_algModFormSubmodule_le Γ K' ρ
  have hcard_le : (Fintype.card (DoubleCosetSpace Γ K') : ℚ) ≤
      (S_d : ℚ) * ((κ_d : ℚ) * (D.q₀ : ℚ) ^ 9 * D.genusMass) := by
    have h1 := card_doubleCosetSpace_le_of_mass Γ K' hstab' hS
    rw [weightedGenusMass_level_index Γ hK hidx hstab, hmass] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right hκ hmass_nonneg
  have hV_le : (Module.finrank 𝕜 V : ℚ) ≤ 8 * (D.e : ℚ) ^ 3 := by
    have hVz : (Module.finrank 𝕜 V : ℤ) ≤ 8 * (D.e : ℤ) ^ 3 :=
      hdimV.trans (u3WeylDim_oddWeight_le_eight_mul_cube he)
    exact_mod_cast hVz
  calc
    (Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ) : ℚ)
        ≤ (Fintype.card (DoubleCosetSpace Γ K') : ℚ) * (Module.finrank 𝕜 V : ℚ) := hfin_le
    _ ≤ ((S_d : ℚ) * ((κ_d : ℚ) * (D.q₀ : ℚ) ^ 9 * D.genusMass)) * (8 * (D.e : ℚ) ^ 3) :=
          mul_le_mul hcard_le hV_le (Nat.cast_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hmass_nonneg))
    _ = fixedQuadDimConst S_d κ_d D.genusMass * (D.q₀ : ℚ) ^ 9 * (D.e : ℚ) ^ 3 := by
          unfold fixedQuadDimConst; ring

/-- Shifted-weight sharp specialization: when $\dim V \le \dim V_{(2e-2, e-1, 0)} = e^3$, the
factor $8$ drops out, giving $\dim_{\mathbb{k}} M(\Gamma, K'; V) \le
S_d \kappa_d M_d \cdot q_0^9 \cdot e^3$. -/
theorem definiteU3_principalCongruence_dim_le_shifted_poly
    (D : FixedQuadraticU3Datum)
    (Γ K₁ K' : Subgroup G) (hK : K' ≤ K₁) (hidx : K'.relIndex K₁ ≠ 0)
    [Fintype (DoubleCosetSpace Γ K₁)]
    (hstab : ∀ g : G, Finite (arithStabilizer Γ K₁ g))
    (hmass : weightedGenusMass Γ K₁ = D.genusMass)
    {S_d κ_d : ℕ}
    (hS : ∀ x : DoubleCosetSpace Γ K', arithStabilizerCard Γ K' x ≤ S_d)
    (hκ : (K'.relIndex K₁ : ℚ) ≤ (κ_d : ℚ) * (D.q₀ : ℚ) ^ 9)
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 Γ V)
    (hdimV : (Module.finrank 𝕜 V : ℤ) ≤
      u3WeylDim (2 * (D.e : ℤ) - 2) ((D.e : ℤ) - 1) 0) :
    (Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ) : ℚ) ≤
      (S_d : ℚ) * (κ_d : ℚ) * D.genusMass * (D.q₀ : ℚ) ^ 9 * (D.e : ℚ) ^ 3 := by
  have _ : Finite (DoubleCosetSpace Γ K') := finite_doubleCosetSpace_of_le Γ hK hidx
  have _ : Fintype (DoubleCosetSpace Γ K') := Fintype.ofFinite _
  have hstab' : ∀ g : G, Finite (arithStabilizer Γ K' g) := fun g ↦
    Finite.of_injective (Subgroup.inclusion (arithStabilizer_mono hK g))
      (Subgroup.inclusion_injective _)
  have hmass_nonneg : 0 ≤ D.genusMass := by
    rw [← hmass]
    unfold weightedGenusMass
    exact Finset.sum_nonneg fun x _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hfin_le : (Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ) : ℚ) ≤
      (Fintype.card (DoubleCosetSpace Γ K') : ℚ) * (Module.finrank 𝕜 V : ℚ) := by
    exact_mod_cast finrank_algModFormSubmodule_le Γ K' ρ
  have hcard_le : (Fintype.card (DoubleCosetSpace Γ K') : ℚ) ≤
      (S_d : ℚ) * ((κ_d : ℚ) * (D.q₀ : ℚ) ^ 9 * D.genusMass) := by
    have h1 := card_doubleCosetSpace_le_of_mass Γ K' hstab' hS
    rw [weightedGenusMass_level_index Γ hK hidx hstab, hmass] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right hκ hmass_nonneg
  have hV_le : (Module.finrank 𝕜 V : ℚ) ≤ (D.e : ℚ) ^ 3 := by
    rw [u3WeylDim_shifted_oddWeight] at hdimV
    exact_mod_cast hdimV
  calc
    (Module.finrank 𝕜 (algModFormSubmodule Γ K' ρ) : ℚ)
        ≤ (Fintype.card (DoubleCosetSpace Γ K') : ℚ) * (Module.finrank 𝕜 V : ℚ) := hfin_le
    _ ≤ ((S_d : ℚ) * ((κ_d : ℚ) * (D.q₀ : ℚ) ^ 9 * D.genusMass)) * ((D.e : ℚ) ^ 3) :=
          mul_le_mul hcard_le hV_le (Nat.cast_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hmass_nonneg))
    _ = (S_d : ℚ) * (κ_d : ℚ) * D.genusMass * (D.q₀ : ℚ) ^ 9 * (D.e : ℚ) ^ 3 := by ring

end MassAndDimension

/-! ### Section 4: Split-Prime Tempered Satake vs. Twisted Borel Eisenstein Trace Separation -/

section TraceSeparation

/-- Weight-$e$ split-prime spherical Hecke trace $a_q = q^e (\alpha_0 + \alpha_1 + \alpha_2)$
associated to a Satake triple $\alpha : \mathrm{Fin}\,3 \to \mathbb{C}$. -/
@[expose]
def temperedSatakeTrace (e q : ℕ) (α : Fin 3 → ℂ) : ℂ :=
  (q : ℂ) ^ e * (α 0 + α 1 + α 2)

/-- Weight-$e$ twisted Borel Eisenstein Hecke trace
$E_q = u_0 q^{2e} + u_1 q^e + u_2$ with unitary character values $u_0, u_1, u_2 \in S^1$. -/
@[expose]
def twistedBorelEisensteinTrace (e q : ℕ) (u : Fin 3 → ℂ) : ℂ :=
  u 0 * (q : ℂ) ^ (2 * e) + u 1 * (q : ℂ) ^ e + u 2

/-- Normalized weight-$e$ untwisted Eisenstein trace $q^e + 1 + q^{-e}$. -/
@[expose]
def normalizedEisensteinTrace (e q : ℕ) : ℂ :=
  (q : ℂ) ^ e + 1 + ((q : ℂ) ^ e)⁻¹

/-- Ramanujan bound $\|a_q\| \le 3 q^e$ for tempered Satake parameters $\|\alpha_i\| = 1$. -/
theorem norm_temperedSatakeTrace_le (e q : ℕ) (α : Fin 3 → ℂ) (hα : ∀ i, ‖α i‖ = 1) :
    ‖temperedSatakeTrace e q α‖ ≤ 3 * (q : ℝ) ^ e := by
  unfold temperedSatakeTrace
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hsum : ‖α 0 + α 1 + α 2‖ ≤ 3 := by
    calc
      ‖α 0 + α 1 + α 2‖ ≤ ‖α 0 + α 1‖ + ‖α 2‖ := norm_add_le _ _
      _ ≤ ‖α 0‖ + ‖α 1‖ + ‖α 2‖ := by linarith [norm_add_le (α 0) (α 1)]
      _ = 3 := by rw [hα 0, hα 1, hα 2]; norm_num
  have hq : 0 ≤ (q : ℝ) ^ e := by positivity
  nlinarith

private lemma real_pow_ge_of_ge {k q e : ℕ} (hk : 1 ≤ k) (hq : k ≤ q) (he : 1 ≤ e) :
    (k : ℝ) ≤ (q : ℝ) ^ e := by
  have hk_le : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    (k : ℝ) ≤ (q : ℝ) := hk_le
    _ = (q : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (q : ℝ) ^ e := pow_le_pow_right₀ (by linarith) he

private lemma eisenstein_trace_gap_of_bound {e q : ℕ} (he : 1 ≤ e) (hq : 7 ≤ q)
    (u : Fin 3 → ℂ) (hu : ∀ i, ‖u i‖ = 1) (a : ℂ) (ha : ‖a‖ ≤ 3 * (q : ℝ) ^ e) :
    (q : ℝ) ^ (2 * e) - 4 * (q : ℝ) ^ e - 1 ≤ ‖twistedBorelEisensteinTrace e q u - a‖ ∧
      (4 : ℝ) < ‖twistedBorelEisensteinTrace e q u - a‖ ∧
      ‖twistedBorelEisensteinTrace e q u - a‖ ≤ (q : ℝ) ^ (2 * e) + 4 * (q : ℝ) ^ e + 1 := by
  have hmain : ‖u 0 * (q : ℂ) ^ (2 * e)‖ = (q : ℝ) ^ (2 * e) := by
    rw [norm_mul, hu 0, one_mul, norm_pow, Complex.norm_natCast]
  have hmid : ‖u 1 * (q : ℂ) ^ e‖ = (q : ℝ) ^ e := by
    rw [norm_mul, hu 1, one_mul, norm_pow, Complex.norm_natCast]
  have hrem : ‖u 1 * (q : ℂ) ^ e + u 2 - a‖ ≤ 4 * (q : ℝ) ^ e + 1 := by
    calc
      ‖u 1 * (q : ℂ) ^ e + u 2 - a‖
          ≤ ‖u 1 * (q : ℂ) ^ e + u 2‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ ‖u 1 * (q : ℂ) ^ e‖ + ‖u 2‖ + ‖a‖ := by
            linarith [norm_add_le (u 1 * (q : ℂ) ^ e) (u 2)]
      _ ≤ (q : ℝ) ^ e + 1 + 3 * (q : ℝ) ^ e := by rw [hmid, hu 2]; linarith
      _ = 4 * (q : ℝ) ^ e + 1 := by ring
  have hsplit : twistedBorelEisensteinTrace e q u - a =
      u 0 * (q : ℂ) ^ (2 * e) + (u 1 * (q : ℂ) ^ e + u 2 - a) := by
    unfold twistedBorelEisensteinTrace; ring
  have hlow : (q : ℝ) ^ (2 * e) - 4 * (q : ℝ) ^ e - 1 ≤
      ‖twistedBorelEisensteinTrace e q u - a‖ := by
    rw [hsplit]
    have hrev := norm_sub_norm_le (u 0 * (q : ℂ) ^ (2 * e)) (-(u 1 * (q : ℂ) ^ e + u 2 - a))
    rw [sub_neg_eq_add, norm_neg, hmain] at hrev
    linarith
  have hhigh : ‖twistedBorelEisensteinTrace e q u - a‖ ≤
      (q : ℝ) ^ (2 * e) + 4 * (q : ℝ) ^ e + 1 := by
    rw [hsplit]
    have htri := norm_add_le (u 0 * (q : ℂ) ^ (2 * e)) (u 1 * (q : ℂ) ^ e + u 2 - a)
    rw [hmain] at htri
    linarith
  have hqe : (7 : ℝ) ≤ (q : ℝ) ^ e := real_pow_ge_of_ge (by decide) hq he
  have hpow2 : (q : ℝ) ^ (2 * e) = ((q : ℝ) ^ e) ^ 2 := by rw [mul_comm, pow_mul]
  have hgt4 : (4 : ℝ) < (q : ℝ) ^ (2 * e) - 4 * (q : ℝ) ^ e - 1 := by rw [hpow2]; nlinarith
  exact ⟨hlow, lt_of_lt_of_le hgt4 hlow, hhigh⟩

/-- **Split-Prime Satake vs. Twisted Borel Eisenstein Trace Separation ($> 4$)**:
for every `FixedQuadraticU3Datum` $D$ with $e \ge 1$ and $q \ge 7$, every unitary twist triple
$u : \mathrm{Fin}\,3 \to \mathbb{C}$ ($\|u_i\| = 1$), and every tempered Satake triple
$\alpha : \mathrm{Fin}\,3 \to \mathbb{C}$ ($\|\alpha_i\| = 1$),
$$
  4 < q^{2e} - 4 q^e - 1
  \le \|E_q(u) - a_q(\alpha)\|
  \le q^{2e} + 4 q^e + 1.
$$ -/
theorem definiteU3_satake_vs_eisenstein_trace_gap_gt_four
    (D : FixedQuadraticU3Datum) (he : 1 ≤ D.e) (hq : 7 ≤ D.q)
    (u α : Fin 3 → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hα : ∀ i, ‖α i‖ = 1) :
    (D.q : ℝ) ^ (2 * D.e) - 4 * (D.q : ℝ) ^ D.e - 1 ≤
        ‖twistedBorelEisensteinTrace D.e D.q u - temperedSatakeTrace D.e D.q α‖ ∧
      (4 : ℝ) <
        ‖twistedBorelEisensteinTrace D.e D.q u - temperedSatakeTrace D.e D.q α‖ ∧
      ‖twistedBorelEisensteinTrace D.e D.q u - temperedSatakeTrace D.e D.q α‖ ≤
        (D.q : ℝ) ^ (2 * D.e) + 4 * (D.q : ℝ) ^ D.e + 1 :=
  eisenstein_trace_gap_of_bound he hq u hu _ (norm_temperedSatakeTrace_le D.e D.q α hα)

/-- Normalized untwisted trace gap $> 4$: for $e \ge 1$ and $q \ge 7$,
$4 < q^e - 2 + q^{-e} \le \|(q^e + 1 + q^{-e}) - (\alpha_0 + \alpha_1 + \alpha_2)\|$. -/
theorem definiteU3_normalized_eisenstein_trace_gap_gt_four
    (D : FixedQuadraticU3Datum) (he : 1 ≤ D.e) (hq : 7 ≤ D.q)
    (α : Fin 3 → ℂ) (hα : ∀ i, ‖α i‖ = 1) :
    (4 : ℝ) < ‖normalizedEisensteinTrace D.e D.q - (α 0 + α 1 + α 2)‖ := by
  have hqe : (7 : ℝ) ≤ (D.q : ℝ) ^ D.e := real_pow_ge_of_ge (by decide) hq he
  have hpos : (0 : ℝ) < (D.q : ℝ) ^ D.e := by linarith
  have heis_real : normalizedEisensteinTrace D.e D.q =
      (((D.q : ℝ) ^ D.e + 1 + ((D.q : ℝ) ^ D.e)⁻¹ : ℝ) : ℂ) := by
    unfold normalizedEisensteinTrace
    push_cast
    rfl
  have hneis : ‖normalizedEisensteinTrace D.e D.q‖ =
      (D.q : ℝ) ^ D.e + 1 + ((D.q : ℝ) ^ D.e)⁻¹ := by
    rw [heis_real, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖α 0 + α 1 + α 2‖ ≤ 3 := by
    calc
      ‖α 0 + α 1 + α 2‖ ≤ ‖α 0 + α 1‖ + ‖α 2‖ := norm_add_le _ _
      _ ≤ ‖α 0‖ + ‖α 1‖ + ‖α 2‖ := by linarith [norm_add_le (α 0) (α 1)]
      _ = 3 := by rw [hα 0, hα 1, hα 2]; norm_num
  have hrev := norm_sub_norm_le (normalizedEisensteinTrace D.e D.q) (α 0 + α 1 + α 2)
  rw [hneis] at hrev
  have hinv_pos : (0 : ℝ) < ((D.q : ℝ) ^ D.e)⁻¹ := inv_pos.mpr hpos
  linarith

/-- Logarithmic archimedean cap for the trace difference: for $q \ge 5$ and $e \ge 1$,
$q^{2e} + 4 q^e + 1 \le q^{3e}$ and hence
$\log(q^{2e} + 4 q^e + 1) \le 3 e \log q$. -/
theorem log_eisensteinTraceGapCap_le {q e : ℕ} (hq : 5 ≤ q) (he : 1 ≤ e) :
    (q : ℝ) ^ (2 * e) + 4 * (q : ℝ) ^ e + 1 ≤ (q : ℝ) ^ (3 * e) ∧
      Real.log ((q : ℝ) ^ (2 * e) + 4 * (q : ℝ) ^ e + 1) ≤ 3 * (e : ℝ) * Real.log (q : ℝ) := by
  have hqe : (5 : ℝ) ≤ (q : ℝ) ^ e := real_pow_ge_of_ge (by decide) hq he
  have hpow2 : (q : ℝ) ^ (2 * e) = ((q : ℝ) ^ e) ^ 2 := by rw [mul_comm, pow_mul]
  have hpow3 : (q : ℝ) ^ (3 * e) = ((q : ℝ) ^ e) ^ 3 := by rw [mul_comm, pow_mul]
  have hle : (q : ℝ) ^ (2 * e) + 4 * (q : ℝ) ^ e + 1 ≤ (q : ℝ) ^ (3 * e) := by
    rw [hpow2, hpow3]
    nlinarith [sq_nonneg ((q : ℝ) ^ e - 5)]
  have hpos : (0 : ℝ) < (q : ℝ) ^ (2 * e) + 4 * (q : ℝ) ^ e + 1 := by positivity
  have hlog : Real.log ((q : ℝ) ^ (2 * e) + 4 * (q : ℝ) ^ e + 1) ≤
      3 * (e : ℝ) * Real.log (q : ℝ) := by
    calc
      Real.log ((q : ℝ) ^ (2 * e) + 4 * (q : ℝ) ^ e + 1)
          ≤ Real.log ((q : ℝ) ^ (3 * e)) := Real.log_le_log hpos hle
      _ = ((3 * e : ℕ) : ℝ) * Real.log (q : ℝ) := Real.log_pow _ _
      _ = 3 * (e : ℝ) * Real.log (q : ℝ) := by push_cast; ring
  exact ⟨hle, hlog⟩

end TraceSeparation

/-! ### Section 5: Closed `0`-Binder Ground Realizations and Drop-One Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Closed `0`-binder ground realization of `FixedQuadraticU3Datum`, admissibility over
$\mathbb{Q}(\sqrt{-3})$ ($q = 7$, $q_0 = 5$) and $\mathbb{Q}(\sqrt{-7})$ ($q = 11$, $q_0 = 2$),
concrete finite-group mass/dimension verification on `ZMod 2` ($S_d = 2$, $M_d = 1/2$, $q_0 = 2$),
and exact split-prime Satake--Eisenstein trace separation at $q = 7$, $e = 1$. -/
theorem unitaryThreeDimension_ground_realization :
    let D₃ : FixedQuadraticU3Datum := ⟨3, 5, 1, 1 / 6, 7⟩
    let D₇ : FixedQuadraticU3Datum := ⟨7, 2, 1, 1 / 2, 11⟩
    let ρ₀ : Representation ℚ (⊤ : Subgroup (Multiplicative (ZMod 2))) ℚ := 1
    IsAdmissibleU3Datum D₃ ∧
      IsAdmissibleU3Datum D₇ ∧
      IsSplitPrimeInImagQuad 7 2 ∧ ¬ IsSplitPrimeInImagQuad 3 2 ∧
      gl3FiniteCard 7 = 33784128 ∧ gl3FiniteCard 7 < 7 ^ 9 ∧
      u3InertFiniteCard 2 = 648 ∧ 2 ^ 9 < u3InertFiniteCard 2 ∧
      u3RamifiedFiniteCard 3 = 34992 ∧ u3RamifiedFiniteCard 3 < 2 * 3 ^ 9 ∧
      u3WeylDim 0 0 0 = 1 ∧ u3WeylDim 2 1 0 = 8 ∧
      (4 : ℝ) < ‖twistedBorelEisensteinTrace 1 7 ![1, 1, 1] -
          temperedSatakeTrace 1 7 ![1, Complex.I, -Complex.I]‖ ∧
      ‖twistedBorelEisensteinTrace 1 7 ![1, 1, 1] -
          temperedSatakeTrace 1 7 ![1, Complex.I, -Complex.I]‖ = 50 ∧
      (Module.finrank ℚ
          (algModFormSubmodule (G := Multiplicative (ZMod 2)) ⊤ ⊤ ρ₀) : ℚ) ≤
        fixedQuadDimConst 2 1 (1 / 2) * (2 : ℚ) ^ 9 * (1 : ℚ) ^ 3 := by
  dsimp only
  have hD3 : IsAdmissibleU3Datum ⟨3, 5, 1, 1 / 6, 7⟩ := by
    refine ⟨⟨by norm_num, by decide⟩, by decide, by decide, by norm_num, by decide,
      ⟨by norm_num, Or.inr ⟨by decide, ⟨2, by decide⟩⟩⟩, by decide⟩
  have hD7 : IsAdmissibleU3Datum ⟨7, 2, 1, 1 / 2, 11⟩ := by
    refine ⟨⟨by norm_num, by decide⟩, by decide, by decide, by norm_num, by decide,
      ⟨by norm_num, Or.inr ⟨by decide, ⟨2, by decide⟩⟩⟩, by decide⟩
  have h2_7 : IsSplitPrimeInImagQuad 7 2 := (isSplitPrimeInImagQuad_two_iff 7).mpr (by decide)
  have h2_3 : ¬ IsSplitPrimeInImagQuad 3 2 := fun h ↦ by
    have h8 := (isSplitPrimeInImagQuad_two_iff 3).mp h; omega
  have hval : twistedBorelEisensteinTrace 1 7 ![1, 1, 1] -
      temperedSatakeTrace 1 7 ![1, Complex.I, -Complex.I] = (50 : ℂ) := by
    unfold twistedBorelEisensteinTrace temperedSatakeTrace
    change (1 : ℂ) * (7 : ℂ) ^ 2 + 1 * (7 : ℂ) ^ 1 + 1 -
      (7 : ℂ) ^ 1 * (1 + Complex.I + (-Complex.I)) = 50
    ring
  have hnorm50 : ‖twistedBorelEisensteinTrace 1 7 ![1, 1, 1] -
      temperedSatakeTrace 1 7 ![1, Complex.I, -Complex.I]‖ = 50 := by
    rw [hval]
    norm_num
  have hdim_ex : (Module.finrank ℚ
      (algModFormSubmodule (G := Multiplicative (ZMod 2)) ⊤ ⊤
        (1 : Representation ℚ (⊤ : Subgroup (Multiplicative (ZMod 2))) ℚ)) : ℚ) ≤
      fixedQuadDimConst 2 1 (1 / 2) * (2 : ℚ) ^ 9 * (1 : ℚ) ^ 3 := by
    have : Finite (DoubleCosetSpace (G := Multiplicative (ZMod 2)) ⊤ ⊤) := Quotient.finite _
    classical
    let _ : Fintype (DoubleCosetSpace (G := Multiplicative (ZMod 2)) ⊤ ⊤) := Fintype.ofFinite _
    have hcard : Fintype.card (DoubleCosetSpace (G := Multiplicative (ZMod 2)) ⊤ ⊤) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨Quotient.mk _ 1, fun x ↦ Quotient.inductionOn x fun g ↦ ?_⟩
      exact (Quotient.sound (show DoubleCosetRel (⊤ : Subgroup _) ⊤ 1 g from
        ⟨g, Subgroup.mem_top _, 1, Subgroup.mem_top _, by group⟩)).symm
    have hfr := finrank_algModFormSubmodule_le (G := Multiplicative (ZMod 2)) ⊤ ⊤
      (1 : Representation ℚ (⊤ : Subgroup (Multiplicative (ZMod 2))) ℚ)
    rw [hcard, one_mul, Module.finrank_self] at hfr
    have hq : (Module.finrank ℚ
        (algModFormSubmodule (G := Multiplicative (ZMod 2)) ⊤ ⊤
          (1 : Representation ℚ (⊤ : Subgroup (Multiplicative (ZMod 2))) ℚ)) : ℚ) ≤ 1 := by
      exact_mod_cast hfr
    unfold fixedQuadDimConst
    linarith
  refine ⟨hD3, hD7, h2_7, h2_3, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by linarith, hnorm50, hdim_ex⟩

/-- Drop-one sharpness counterexamples for Mod 1:
1. Dropping $q \ge 7$ to $q = 5$ ($e = 1$): twisted trace gap equals exactly $4$ ($\not> 4$) and
   normalized untwisted gap equals $16/5 < 4$.
2. Dropping $e \ge 1$ to $e = 0$ ($q = 7$): trace gap collapses to $0 \not> 4$.
3. Dropping temperedness ($\|\alpha_i\| = 1$) at $q = 7$, $e = 1$: the abelian CAP Satake triple
   $(7, 1, 7^{-1})$ matches the Eisenstein trace identically (gap $= 0 \not> 4$), and
   `abelianSatakeTriple 7 1` fails `IsRamanujanPure`.
4. Dropping the factor $2$ at an inert prime: $p^9 < |\mathrm{U}_3(\mathbb{F}_p)|$ for every
   $p \ge 2$ (specifically $512 < 648$ at $p = 2$). -/
theorem unitaryThreeDimension_sharpness_counterexamples :
    -- (1) Dropping q >= 7 to q = 5 breaks strict > 4 (both twisted and normalized)
    (‖twistedBorelEisensteinTrace 1 5 ![1, -1, -1] - temperedSatakeTrace 1 5 ![1, 1, 1]‖ = 4 ∧
      ¬ ((4 : ℝ) <
        ‖twistedBorelEisensteinTrace 1 5 ![1, -1, -1] - temperedSatakeTrace 1 5 ![1, 1, 1]‖) ∧
      ‖normalizedEisensteinTrace 1 5 - ((1 : ℂ) + 1 + 1)‖ = 16 / 5 ∧
      ¬ ((4 : ℝ) < ‖normalizedEisensteinTrace 1 5 - ((1 : ℂ) + 1 + 1)‖)) ∧
    -- (2) Dropping e >= 1 to e = 0 collapses the trace gap to 0
    (‖twistedBorelEisensteinTrace 0 7 ![1, 1, 1] - temperedSatakeTrace 0 7 ![1, 1, 1]‖ = 0) ∧
    -- (3) Dropping temperedness: abelian CAP triple at q = 7, e = 1 has trace gap 0
    (‖twistedBorelEisensteinTrace 1 7 ![1, 1, 1] -
        temperedSatakeTrace 1 7 ![(7 : ℂ), 1, (7 : ℂ)⁻¹]‖ = 0 ∧
      ¬ (∀ i : Fin 3, ‖(![(7 : ℂ), 1, (7 : ℂ)⁻¹] : Fin 3 → ℂ) i‖ = 1)) ∧
    -- (4) Dropping the factor 2 at inert primes fails for every p >= 2
    (∀ p : ℕ, 2 ≤ p → p ^ 9 < u3InertFiniteCard p) := by
  have h1a : twistedBorelEisensteinTrace 1 5 ![1, -1, -1] -
      temperedSatakeTrace 1 5 ![1, 1, 1] = (4 : ℂ) := by
    unfold twistedBorelEisensteinTrace temperedSatakeTrace
    change (1 : ℂ) * (5 : ℂ) ^ 2 + (-1) * (5 : ℂ) ^ 1 + (-1) -
      (5 : ℂ) ^ 1 * (1 + 1 + 1) = 4
    ring
  have h1a_n : ‖twistedBorelEisensteinTrace 1 5 ![1, -1, -1] -
      temperedSatakeTrace 1 5 ![1, 1, 1]‖ = 4 := by
    rw [h1a]; norm_num
  have h1b : normalizedEisensteinTrace 1 5 - ((1 : ℂ) + 1 + 1) = ((16 / 5 : ℝ) : ℂ) := by
    unfold normalizedEisensteinTrace
    push_cast
    norm_num
  have h1b_n : ‖normalizedEisensteinTrace 1 5 - ((1 : ℂ) + 1 + 1)‖ = 16 / 5 := by
    rw [h1b, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h2 : ‖twistedBorelEisensteinTrace 0 7 ![1, 1, 1] -
      temperedSatakeTrace 0 7 ![1, 1, 1]‖ = 0 := by
    unfold twistedBorelEisensteinTrace temperedSatakeTrace
    change ‖(1 : ℂ) * (7 : ℂ) ^ 0 + 1 * (7 : ℂ) ^ 0 + 1 -
      (7 : ℂ) ^ 0 * (1 + 1 + 1)‖ = 0
    norm_num
  have h3a : twistedBorelEisensteinTrace 1 7 ![1, 1, 1] -
      temperedSatakeTrace 1 7 ![(7 : ℂ), 1, (7 : ℂ)⁻¹] = 0 := by
    unfold twistedBorelEisensteinTrace temperedSatakeTrace
    change (1 : ℂ) * (7 : ℂ) ^ 2 + 1 * (7 : ℂ) ^ 1 + 1 -
      (7 : ℂ) ^ 1 * ((7 : ℂ) + 1 + (7 : ℂ)⁻¹) = 0
    norm_num
  have h3a_n : ‖twistedBorelEisensteinTrace 1 7 ![1, 1, 1] -
      temperedSatakeTrace 1 7 ![(7 : ℂ), 1, (7 : ℂ)⁻¹]‖ = 0 := by
    rw [h3a, norm_zero]
  have h3b : ¬ (∀ i : Fin 3, ‖(![(7 : ℂ), 1, (7 : ℂ)⁻¹] : Fin 3 → ℂ) i‖ = 1) := by
    intro h
    have h0 := h 0
    change ‖(7 : ℂ)‖ = 1 at h0
    norm_num at h0
  refine ⟨⟨h1a_n, by rw [h1a_n]; norm_num, h1b_n, by rw [h1b_n]; norm_num⟩, h2, ⟨h3a_n, h3b⟩,
    fun p hp ↦ (u3InertFiniteCard_bounds hp).1⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.UnitaryThreeDimension
