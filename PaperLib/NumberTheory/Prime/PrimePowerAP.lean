/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.RubanNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ClassFieldHecke.Linnik.Theorem

/-!
# Primes in Prime-Power Arithmetic Progressions and Linnik Interfaces

This module develops quantitative interfaces for the least prime in arithmetic progressions to
general moduli and to prime-power moduli $q = p^N$, together with unconditional existence bounds
via Linnik's theorem and applications to prime $p$-adic unit approximation under standard Lean
axioms:

* pointwise and asymptotic general-modulus Linnik predicates `PaperLib.Nat.PrimeInAPBoundAt` and
  `PaperLib.Nat.PrimeInAPBound` ($l \le C q^L$ for some $C > 0$ and all sufficiently large $q$),
  alongside the exponent-$5$ pointwise specialization `PaperLib.Nat.XylourisLinnikBoundAt`;
* pointwise and asymptotic prime-power Linnik predicates `PaperLib.Nat.PrimeInPrimePowerAPBoundAt`
  and `PaperLib.Nat.PrimeInPrimePowerAPBound` ($l \le C p^{L N}$ for some $C > 0$ and all
  sufficiently large $N$);
* admissible prime-power progression exponents `PaperLib.Nat.AdmissiblePrimePowerAPExponentAt` and
  `PaperLib.Nat.AdmissiblePrimePowerAPExponent` (a prime $l \le p^K$ in every coprime residue class
  modulo $p^{\lceil \tau K \rceil_+ + 1}$), together with the Banks–Shparlinski parameter
  $\tau_{\mathrm{BS}} = 0.4736$ (`PaperLib.Nat.banksShparlinskiExponent`,
  `PaperLib.Nat.BanksShparlinskiPrimeInAP`, `PaperLib.Nat.banksShparlinskiThreshold`);
* concrete base-case witnesses, non-tautology and sharpness obstructions, monotonicity in $L$ and
  antitonicity in $\tau$, reductions from general-modulus and prime-power Linnik bounds to
  admissible exponents, unconditional Linnik-derived existence theorems for every prime $p$, and
  prime $p$-adic unit approximation theorems with respect to `PaperLib.PadicInt.fracNorm`.

## Main definitions

- `PaperLib.Nat.XylourisLinnikBoundAt`, `PaperLib.Nat.PrimeInAPBoundAt`,
  `PaperLib.Nat.PrimeInAPBound`
- `PaperLib.Nat.PrimeInPrimePowerAPBoundAt`, `PaperLib.Nat.PrimeInPrimePowerAPBound`
- `PaperLib.Nat.AdmissiblePrimePowerAPExponentAt`, `PaperLib.Nat.AdmissiblePrimePowerAPExponent`
- `PaperLib.Nat.banksShparlinskiExponent`, `PaperLib.Nat.BanksShparlinskiPrimeInAP`,
  `PaperLib.Nat.banksShparlinskiThreshold`

## Main results

- `PaperLib.Nat.xylourisLinnikBoundAt_three`, `PaperLib.Nat.xylourisLinnikBoundAt_five`,
  `PaperLib.Nat.not_xylourisLinnikBoundAt_zero`, `PaperLib.Nat.primeInAPBoundAt_three_five`,
  `PaperLib.Nat.not_primeInAPBoundAt_zero`, `PaperLib.Nat.PrimeInAPBoundAt.mono`,
  `PaperLib.Nat.PrimeInAPBound.mono`
- `PaperLib.Nat.not_primeInPrimePowerAPBoundAt_of_nonpos`,
  `PaperLib.Nat.not_primeInPrimePowerAPBound_of_nonpos`,
  `PaperLib.Nat.primeInPrimePowerAPBound_one`, `PaperLib.Nat.not_primeInPrimePowerAPBound_zero`
- `PaperLib.Nat.PrimeInPrimePowerAPBoundAt.mono`, `PaperLib.Nat.PrimeInPrimePowerAPBound.mono`
- `PaperLib.Nat.admissiblePrimePowerAPExponentAt_three_four_quarter`,
  `PaperLib.Nat.admissiblePrimePowerAPExponentAt_two_six_banksShparlinskiExponent`,
  `PaperLib.Nat.not_admissiblePrimePowerAPExponent_of_one_le`,
  `PaperLib.Nat.AdmissiblePrimePowerAPExponentAt.anti`,
  `PaperLib.Nat.AdmissiblePrimePowerAPExponent.anti`
- `PaperLib.Nat.primeInPrimePowerAPBound_of_primeInAPBound`,
  `PaperLib.Nat.admissiblePrimePowerAPExponent_of_primeInPrimePowerAPBound`,
  `PaperLib.Nat.admissiblePrimePowerAPExponent_of_primeInAPBound`
- `PaperLib.Nat.exists_primeInAPBound`, `PaperLib.Nat.exists_primeInPrimePowerAPBound`,
  `PaperLib.Nat.exists_admissiblePrimePowerAPExponent_pos`,
  `PaperLib.Nat.exists_prime_fracNorm_lt_rpow_neg`
- `PaperLib.Nat.exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponentAt`,
  `PaperLib.Nat.exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponent`,
  `PaperLib.Nat.exists_prime_fracNorm_lt_rpow_neg_of_banksShparlinskiPrimeInAP`,
  `PaperLib.Nat.exists_prime_fracNorm_lt_rpow_neg_of_primeInAPBound`,
  `PaperLib.Nat.exists_prime_le_sixty_four_fracNorm_lt_banksShparlinski`

## References

- Yu. V. Linnik, *On the least prime in an arithmetic progression. I. The basic theorem*,
  *Rec. Math. (Mat. Sbornik) N.S.* **15** (57) (1944), 139–178.
- T. Xylouris, *On the least prime in an arithmetic progression and estimates for the zeros of
  Dirichlet $L$-functions*, *Acta Arithmetica* **150** (2011), no. 1, 65–91,
  DOI: `10.4064/aa150-1-4`.
- W. D. Banks and I. E. Shparlinski, *Bounds on short character sums and $L$-functions with
  characters to a powerful modulus*, *Journal d'Analyse Mathématique* **139** (2019), 239–263,
  DOI: `10.1007/s11854-019-0060-4`.
- D. R. Heath-Brown, *Zero-free regions for Dirichlet $L$-functions, and the least prime in an
  arithmetic progression*, *Proceedings of the London Mathematical Society* (3) **64** (1992),
  no. 2, 265–338, DOI: `10.1112/plms/s3-64.2.265`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, DOI: `10.1017/cbo9780511618314`.
-/

public section

namespace PaperLib.Nat

/-! ### General-Modulus Linnik and Prime-Power Progression Predicates -/

section Definitions

/-- Pointwise exponent-$5$ Linnik predicate at constant $C \in \mathbb{R}$ and modulus $q \in
\mathbb{N}$: for every $a \in \mathbb{N}$ coprime to $q$, there exists a prime $l \equiv a \pmod q$
satisfying $l \le C q^5$. -/
def XylourisLinnikBoundAt (C : ℝ) (q : ℕ) : Prop :=
  ∀ a : ℕ, a.Coprime q → ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) ≤ C * (q : ℝ) ^ (5 : ℕ)

/-- Unfolding characterization of `PaperLib.Nat.XylourisLinnikBoundAt`. -/
@[grind =]
theorem xylourisLinnikBoundAt_iff {C : ℝ} {q : ℕ} :
    XylourisLinnikBoundAt C q ↔
      ∀ a : ℕ, a.Coprime q →
        ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) ≤ C * (q : ℝ) ^ (5 : ℕ) := by
  rfl

/-- Pointwise Linnik predicate at constant $C \in \mathbb{R}$, modulus $q \in \mathbb{N}$, and
real exponent $L$: for every $a \in \mathbb{N}$ coprime to $q$, there exists a prime
$l \equiv a \pmod q$ satisfying $l \le C q^L$. -/
def PrimeInAPBoundAt (C : ℝ) (q : ℕ) (L : ℝ) : Prop :=
  ∀ a : ℕ, a.Coprime q → ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) ≤ C * (q : ℝ) ^ L

/-- Unfolding characterization of `PaperLib.Nat.PrimeInAPBoundAt`. -/
@[grind =]
theorem primeInAPBoundAt_iff {C : ℝ} {q : ℕ} {L : ℝ} :
    PrimeInAPBoundAt C q L ↔
      ∀ a : ℕ, a.Coprime q →
        ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) ≤ C * (q : ℝ) ^ L := by
  rfl

/-- Equivalence between `PaperLib.Nat.XylourisLinnikBoundAt` and `PaperLib.Nat.PrimeInAPBoundAt`
at exponent $L = 5$. -/
theorem xylourisLinnikBoundAt_iff_primeInAPBoundAt_five {C : ℝ} {q : ℕ} :
    XylourisLinnikBoundAt C q ↔ PrimeInAPBoundAt C q 5 := by
  simp [xylourisLinnikBoundAt_iff, primeInAPBoundAt_iff]

/-- Asymptotic Linnik predicate at real exponent $L \in \mathbb{R}$: there exist $C > 0$ and
$Q_0 \in \mathbb{N}$ such that for all $q \ge Q_0$ and $a$ coprime to $q$, some prime
$l \equiv a \pmod q$ satisfies $l \le C q^L$. -/
def PrimeInAPBound (L : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℕ, ∀ q ≥ Q₀, PrimeInAPBoundAt C q L

/-- Unfolding characterization of `PaperLib.Nat.PrimeInAPBound`. -/
@[grind =]
theorem primeInAPBound_iff {L : ℝ} :
    PrimeInAPBound L ↔
      ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℕ, ∀ q ≥ Q₀, ∀ a : ℕ, a.Coprime q →
        ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD q] ∧ (l : ℝ) ≤ C * (q : ℝ) ^ L := by
  rfl

/-- `PaperLib.Nat.PrimeInAPBound` holds at $L$ iff `PaperLib.Nat.PrimeInAPBoundAt` holds at
$(C, q, L)$ for some $C > 0$ and all $q \ge Q_0$ beyond some $Q_0 \in \mathbb{N}$. -/
theorem primeInAPBound_iff_exists_at (L : ℝ) :
    PrimeInAPBound L ↔ ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℕ, ∀ q ≥ Q₀, PrimeInAPBoundAt C q L := by
  rfl

/-- Pointwise prime-power Linnik predicate at constant $C \in \mathbb{R}$, modulus $p^N$, and real
exponent $L$: for every coprime $a \in \mathbb{N}$, some prime $l \equiv a \pmod{p^N}$ satisfies
$l \le C p^{L N}$. -/
def PrimeInPrimePowerAPBoundAt (C : ℝ) (p N : ℕ) (L : ℝ) : Prop :=
  ∀ a : ℕ, a.Coprime (p ^ N) →
    ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD p ^ N] ∧ (l : ℝ) ≤ C * (p : ℝ) ^ (L * (N : ℝ))

/-- Unfolding characterization of `PaperLib.Nat.PrimeInPrimePowerAPBoundAt`. -/
@[grind =]
theorem primeInPrimePowerAPBoundAt_iff {C : ℝ} {p N : ℕ} {L : ℝ} :
    PrimeInPrimePowerAPBoundAt C p N L ↔
      ∀ a : ℕ, a.Coprime (p ^ N) →
        ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD p ^ N] ∧ (l : ℝ) ≤ C * (p : ℝ) ^ (L * (N : ℝ)) := by
  rfl

/-- Asymptotic prime-power Linnik predicate at radix $p \in \mathbb{N}$ and exponent $L \in
\mathbb{R}$: there exist $C > 0$ and $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$ and $a$
coprime to $p^N$, some prime $l \equiv a \pmod{p^N}$ satisfies $l \le C p^{L N}$. -/
def PrimeInPrimePowerAPBound (p : ℕ) (L : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, PrimeInPrimePowerAPBoundAt C p N L

/-- Unfolding characterization of `PaperLib.Nat.PrimeInPrimePowerAPBound`. -/
@[grind =]
theorem primeInPrimePowerAPBound_iff {p : ℕ} {L : ℝ} :
    PrimeInPrimePowerAPBound p L ↔
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ, a.Coprime (p ^ N) →
        ∃ l : ℕ, l.Prime ∧ l ≡ a [MOD p ^ N] ∧ (l : ℝ) ≤ C * (p : ℝ) ^ (L * (N : ℝ)) := by
  rfl

/-- `PaperLib.Nat.PrimeInPrimePowerAPBound` holds at $(p, L)$ iff
`PaperLib.Nat.PrimeInPrimePowerAPBoundAt` holds at $(C, p, N, L)$ for some $C > 0$ and all
$N \ge N_0$ beyond some $N_0 \in \mathbb{N}$. -/
theorem primeInPrimePowerAPBound_iff_exists_at (p : ℕ) (L : ℝ) :
    PrimeInPrimePowerAPBound p L ↔
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, PrimeInPrimePowerAPBoundAt C p N L := by
  rfl

/-- Pointwise admissible prime-power progression predicate at $(p, K, \tau)$: for every $a \in
\mathbb{N}$ coprime to $p^{\lceil \tau K \rceil_+ + 1}$, some prime $l \le p^K$ satisfies
$l \equiv a \pmod{p^{\lceil \tau K \rceil_+ + 1}}$. -/
def AdmissiblePrimePowerAPExponentAt (p K : ℕ) (τ : ℝ) : Prop :=
  ∀ a : ℕ, a.Coprime (p ^ (⌈τ * (K : ℝ)⌉₊ + 1)) →
    ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧ l ≡ a [MOD p ^ (⌈τ * (K : ℝ)⌉₊ + 1)]

/-- Unfolding characterization of `PaperLib.Nat.AdmissiblePrimePowerAPExponentAt`. -/
@[grind =]
theorem admissiblePrimePowerAPExponentAt_iff {p K : ℕ} {τ : ℝ} :
    AdmissiblePrimePowerAPExponentAt p K τ ↔
      ∀ a : ℕ, a.Coprime (p ^ (⌈τ * (K : ℝ)⌉₊ + 1)) →
        ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧ l ≡ a [MOD p ^ (⌈τ * (K : ℝ)⌉₊ + 1)] := by
  rfl

/-- Admissible prime-power progression exponent predicate at radix $p \in \mathbb{N}$: there exists
$K_0 > 0$ such that for all $K \ge K_0$ and $a$ coprime to $p^{\lceil \tau K \rceil_+ + 1}$, some
prime $l \le p^K$ satisfies $l \equiv a \pmod{p^{\lceil \tau K \rceil_+ + 1}}$. -/
def AdmissiblePrimePowerAPExponent (p : ℕ) (τ : ℝ) : Prop :=
  ∃ K₀ > (0 : ℕ), ∀ K ≥ K₀, ∀ a : ℕ, a.Coprime (p ^ (⌈τ * (K : ℝ)⌉₊ + 1)) →
    ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧ l ≡ a [MOD p ^ (⌈τ * (K : ℝ)⌉₊ + 1)]

/-- Unfolding characterization of `PaperLib.Nat.AdmissiblePrimePowerAPExponent`. -/
@[grind =]
theorem admissiblePrimePowerAPExponent_iff {p : ℕ} {τ : ℝ} :
    AdmissiblePrimePowerAPExponent p τ ↔
      ∃ K₀ > (0 : ℕ), ∀ K ≥ K₀, ∀ a : ℕ, a.Coprime (p ^ (⌈τ * (K : ℝ)⌉₊ + 1)) →
        ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧ l ≡ a [MOD p ^ (⌈τ * (K : ℝ)⌉₊ + 1)] := by
  rfl

/-- `PaperLib.Nat.AdmissiblePrimePowerAPExponent` holds at $(p, \tau)$ iff
`PaperLib.Nat.AdmissiblePrimePowerAPExponentAt` holds eventually beyond some $K_0 > 0$. -/
theorem admissiblePrimePowerAPExponent_iff_exists_at (p : ℕ) (τ : ℝ) :
    AdmissiblePrimePowerAPExponent p τ ↔
      ∃ K₀ > 0, ∀ K ≥ K₀, AdmissiblePrimePowerAPExponentAt p K τ := by
  rfl

/-- The Banks–Shparlinski admissible progression exponent $\tau_{\mathrm{BS}} = 0.4736$. -/
noncomputable def banksShparlinskiExponent : ℝ := 0.4736

/-- Definitional evaluation of `PaperLib.Nat.banksShparlinskiExponent`. -/
theorem banksShparlinskiExponent_def : banksShparlinskiExponent = (0.4736 : ℝ) := by rfl

/-- Reduced rational form $\tau_{\mathrm{BS}} = 296 / 625$. -/
theorem banksShparlinskiExponent_eq_div : banksShparlinskiExponent = 296 / 625 := by
  norm_num [banksShparlinskiExponent_def]

/-- Positivity of the Banks–Shparlinski exponent $\tau_{\mathrm{BS}} > 0$. -/
theorem banksShparlinskiExponent_pos : 0 < banksShparlinskiExponent := by
  norm_num [banksShparlinskiExponent_def]

/-- Upper bound $\tau_{\mathrm{BS}} < 1$ on the Banks–Shparlinski exponent. -/
theorem banksShparlinskiExponent_lt_one : banksShparlinskiExponent < 1 := by
  norm_num [banksShparlinskiExponent_def]

/-- Banks–Shparlinski's prime-power progression statement at radix $p \in \mathbb{N}$, asserting
that $\tau_{\mathrm{BS}} = 0.4736$ is an admissible prime-power progression exponent at $p$. -/
def BanksShparlinskiPrimeInAP (p : ℕ) : Prop :=
  AdmissiblePrimePowerAPExponent p banksShparlinskiExponent

/-- Unfolding characterization of `PaperLib.Nat.BanksShparlinskiPrimeInAP`. -/
@[simp, grind =]
theorem banksShparlinskiPrimeInAP_iff {p : ℕ} :
    BanksShparlinskiPrimeInAP p ↔ AdmissiblePrimePowerAPExponent p banksShparlinskiExponent := by
  rfl

/-- Positive threshold $K_0(p) > 0$ extracted from a witness of
`PaperLib.Nat.BanksShparlinskiPrimeInAP`. -/
noncomputable def banksShparlinskiThreshold {p : ℕ} (hBS : BanksShparlinskiPrimeInAP p) : ℕ :=
  ((admissiblePrimePowerAPExponent_iff_exists_at p banksShparlinskiExponent).mp
    (banksShparlinskiPrimeInAP_iff.mp hBS)).choose

/-- Definitional unfolding of `PaperLib.Nat.banksShparlinskiThreshold`. -/
theorem banksShparlinskiThreshold_def {p : ℕ} (hBS : BanksShparlinskiPrimeInAP p) :
    banksShparlinskiThreshold hBS =
      ((admissiblePrimePowerAPExponent_iff_exists_at p banksShparlinskiExponent).mp
        (banksShparlinskiPrimeInAP_iff.mp hBS)).choose := by
  rfl

/-- Strict positivity of `PaperLib.Nat.banksShparlinskiThreshold`. -/
theorem banksShparlinskiThreshold_pos {p : ℕ} (hBS : BanksShparlinskiPrimeInAP p) :
    0 < banksShparlinskiThreshold hBS :=
  ((admissiblePrimePowerAPExponent_iff_exists_at p banksShparlinskiExponent).mp
    (banksShparlinskiPrimeInAP_iff.mp hBS)).choose_spec.1

/-- For $K \ge K_0(p)$, `PaperLib.Nat.AdmissiblePrimePowerAPExponentAt` holds at
$(p, K, \tau_{\mathrm{BS}})$. -/
theorem admissiblePrimePowerAPExponentAt_of_banksShparlinskiThreshold_le {p K : ℕ}
    (hBS : BanksShparlinskiPrimeInAP p) (hK : banksShparlinskiThreshold hBS ≤ K) :
    AdmissiblePrimePowerAPExponentAt p K banksShparlinskiExponent :=
  ((admissiblePrimePowerAPExponent_iff_exists_at p banksShparlinskiExponent).mp
    (banksShparlinskiPrimeInAP_iff.mp hBS)).choose_spec.2 K hK

end Definitions

/-! ### Base-Case Witnesses, Non-Tautology Obstructions, and Exponent Monotonicity -/

section WitnessesAndMonotonicity

private lemma exists_prime_le_modEq_of_forall_lt {q B : ℕ} (hq : 0 < q)
    (hfin : ∀ r < q, r.Coprime q → ∃ l : ℕ, l.Prime ∧ l ≤ B ∧ l % q = r)
    {a : ℕ} (ha : a.Coprime q) : ∃ l : ℕ, l.Prime ∧ l ≤ B ∧ l ≡ a [MOD q] :=
  hfin (a % q) (Nat.mod_lt a hq) (by rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm])

/-- Witness at $(C, q) = (1, 3)$: coprime classes modulo $3$ contain primes in
$\{2, 7\} \le 1 \cdot 3^5$. -/
theorem xylourisLinnikBoundAt_three : XylourisLinnikBoundAt 1 3 := by
  have hfin : ∀ r < 3, r.Coprime 3 →
      ∃ l ∈ ({2, 7} : Finset ℕ), l.Prime ∧ l ≤ 3 ^ 5 ∧ l % 3 = r := by decide
  intro a ha
  obtain ⟨l, hp, hle, hm⟩ := exists_prime_le_modEq_of_forall_lt (by decide)
    (fun r hr hrc ↦ let ⟨l, _, hp, hle, hm⟩ := hfin r hr hrc; ⟨l, hp, hle, hm⟩) ha
  exact ⟨l, hp, hm,
    (show (l : ℝ) ≤ ((3 ^ 5 : ℕ) : ℝ) by exact_mod_cast hle).trans_eq (by norm_num)⟩

/-- Base-case witness at $(C, q) = (1, 5)$: coprime classes modulo $5$ contain primes in
$\{2, 3, 11, 19\} \le 1 \cdot 5^5$. -/
theorem xylourisLinnikBoundAt_five : XylourisLinnikBoundAt 1 5 := by
  have hfin : ∀ r < 5, r.Coprime 5 →
      ∃ l ∈ ({2, 3, 11, 19} : Finset ℕ), l.Prime ∧ l ≤ 5 ^ 5 ∧ l % 5 = r := by decide
  intro a ha
  obtain ⟨l, hp, hle, hm⟩ := exists_prime_le_modEq_of_forall_lt (by decide)
    (fun r hr hrc ↦ let ⟨l, _, hp, hle, hm⟩ := hfin r hr hrc; ⟨l, hp, hle, hm⟩) ha
  exact ⟨l, hp, hm,
    (show (l : ℝ) ≤ ((5 ^ 5 : ℕ) : ℝ) by exact_mod_cast hle).trans_eq (by norm_num)⟩

/-- Unconditional satisfiability witness for `PaperLib.Nat.XylourisLinnikBoundAt` at $C = 1$ on
moduli $q \ge 3$. -/
theorem exists_xylourisLinnikBoundAt : ∃ q ≥ 3, XylourisLinnikBoundAt 1 q :=
  ⟨3, le_rfl, xylourisLinnikBoundAt_three⟩

/-- Non-tautology obstruction at $q = 0$: no prime $l$ satisfies $l \le C \cdot 0^5 = 0$. -/
theorem not_xylourisLinnikBoundAt_zero (C : ℝ) : ¬ XylourisLinnikBoundAt C 0 := fun h ↦ by
  obtain ⟨l, hl_prime, _, hl_le⟩ := h 1 (by simp)
  norm_num at hl_le
  exact Nat.not_prime_zero (hl_le ▸ hl_prime)

/-- Unconditional non-tautology witness for `PaperLib.Nat.XylourisLinnikBoundAt`. -/
theorem exists_not_xylourisLinnikBoundAt : ∃ q : ℕ, ∀ C : ℝ, ¬ XylourisLinnikBoundAt C q :=
  ⟨0, not_xylourisLinnikBoundAt_zero⟩

/-- Concrete witness for `PaperLib.Nat.PrimeInAPBoundAt` at $(C, q, L) = (1, 3, 5)$. -/
theorem primeInAPBoundAt_three_five : PrimeInAPBoundAt 1 3 5 :=
  xylourisLinnikBoundAt_iff_primeInAPBoundAt_five.mp xylourisLinnikBoundAt_three

/-- Non-tautology obstruction for `PaperLib.Nat.PrimeInAPBoundAt` at $q = 0$ for every nonzero
exponent $L \ne 0$: no prime $l$ satisfies $l \le C \cdot 0^L = 0$. -/
theorem not_primeInAPBoundAt_zero (C : ℝ) {L : ℝ} (hL : L ≠ 0) : ¬ PrimeInAPBoundAt C 0 L :=
  fun h ↦ by
  obtain ⟨l, hl_prime, _, hl_le⟩ := h 1 (by simp)
  rw [Nat.cast_zero, Real.zero_rpow hL, mul_zero] at hl_le
  linarith [show (2 : ℝ) ≤ l from Nat.ofNat_le_cast.mpr hl_prime.two_le]

/-- Upward monotonicity of `PaperLib.Nat.PrimeInAPBoundAt` in $L_1 \le L_2$ for $C \ge 0$ and
$q \ge 1$. -/
theorem PrimeInAPBoundAt.mono {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 1 ≤ q) {L₁ L₂ : ℝ}
    (hL : L₁ ≤ L₂) (h1 : PrimeInAPBoundAt C q L₁) : PrimeInAPBoundAt C q L₂ := fun a ha ↦ by
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := h1 a ha
  exact ⟨l, hl_prime, hl_mod, hl_le.trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq) hL) hC⟩

/-- Upward monotonicity of `PaperLib.Nat.PrimeInAPBound` in $L_1 \le L_2$. -/
theorem PrimeInAPBound.mono {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) (h1 : PrimeInAPBound L₁) :
    PrimeInAPBound L₂ := by
  rcases h1 with ⟨C, hC_pos, Q₀, hQ₀⟩
  exact ⟨C, hC_pos, max Q₀ 1, fun q hq ↦
    PrimeInAPBoundAt.mono hC_pos.le ((le_max_right Q₀ 1).trans hq) hL
      (hQ₀ q ((le_max_left Q₀ 1).trans hq))⟩

/-- Concrete positive-exponent witness for `PaperLib.Nat.PrimeInPrimePowerAPBoundAt` at
$(1, 3, 1, 5)$. -/
theorem primeInPrimePowerAPBoundAt_three_one_five : PrimeInPrimePowerAPBoundAt 1 3 1 5 := by
  intro a ha
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := xylourisLinnikBoundAt_three a (by simpa using ha)
  exact ⟨l, hl_prime, by simpa using hl_mod, hl_le.trans_eq (by norm_num)⟩

/-- Non-tautology obstruction for `PaperLib.Nat.PrimeInPrimePowerAPBoundAt` when $C < 2$,
$p \ge 1$, and $L \le 0$. -/
theorem not_primeInPrimePowerAPBoundAt_of_nonpos {C : ℝ} (hC : C < 2) {p N : ℕ} (hp : 1 ≤ p)
    {L : ℝ} (hL : L ≤ 0) : ¬ PrimeInPrimePowerAPBoundAt C p N L := fun h ↦ by
  obtain ⟨l, hl_prime, _, hl_le⟩ := h 1 (Nat.coprime_one_left _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : 0 < (p : ℝ) ^ (L * (N : ℝ)) := Real.rpow_pos_of_pos hp_pos _
  have hpow_le : (p : ℝ) ^ (L * (N : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp)
      (mul_nonpos_of_nonpos_of_nonneg hL (Nat.cast_nonneg N))
  have h2 : (2 : ℝ) ≤ l := Nat.ofNat_le_cast.mpr hl_prime.two_le
  nlinarith

/-- Non-tautology obstruction for `PaperLib.Nat.PrimeInPrimePowerAPBound` when $p \ge 2$ and
$L \le 0$. -/
theorem not_primeInPrimePowerAPBound_of_nonpos {p : ℕ} (hp : 2 ≤ p) {L : ℝ} (hL : L ≤ 0) :
    ¬ PrimeInPrimePowerAPBound p L := fun ⟨C, hC_pos, N₀, hN₀⟩ ↦ by
  set N := max N₀ (⌈C⌉₊ + 1)
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN_gt : ⌈C⌉₊ + 1 ≤ N := le_max_right _ _
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := hN₀ N hN_ge 1 (Nat.coprime_one_left _)
  have hpow_gt_N : N < p ^ N :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp N)
  have hpow_ge_two : 2 ≤ p ^ N := by omega
  have hl_mod_eq : l % p ^ N = 1 := by
    rw [Nat.ModEq] at hl_mod
    simpa [Nat.mod_eq_of_lt (show 1 < p ^ N by omega)] using hl_mod
  have hl_ge : p ^ N + 1 ≤ l := by
    rcases le_or_gt (p ^ N + 1) l with h | h
    · exact h
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hl_lt | rfl
      · rw [Nat.mod_eq_of_lt hl_lt] at hl_mod_eq
        exact False.elim (hl_prime.ne_one hl_mod_eq)
      · simp at hl_mod_eq
  have hC_lt : C < ((p ^ N + 1 : ℕ) : ℝ) := by
    have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have h2 : (⌈C⌉₊ : ℝ) < ((p ^ N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈C⌉₊ < p ^ N + 1 by omega)
    linarith
  have hpow_le_one : (p : ℝ) ^ (L * (N : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega))
      (mul_nonpos_of_nonpos_of_nonneg hL (Nat.cast_nonneg N))
  have hl_le_C : (l : ℝ) ≤ C := hl_le.trans (by nlinarith)
  have hl_ge_real : ((p ^ N + 1 : ℕ) : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hl_ge
  linarith

/-- Sharpness witness at $p = 1$: `PaperLib.Nat.PrimeInPrimePowerAPBound 1 L` holds for every
$L \in \mathbb{R}$, witnessed by $C = 2$, $N_0 = 0$, and $l = 2$. -/
theorem primeInPrimePowerAPBound_one (L : ℝ) : PrimeInPrimePowerAPBound 1 L :=
  ⟨2, by positivity, 0, fun _ _ _ _ ↦ ⟨2, Nat.prime_two, by simpa using Nat.modEq_one, by simp⟩⟩

/-- Non-tautology obstruction for `PaperLib.Nat.PrimeInPrimePowerAPBound` at $p = 0$ for all
$L \in \mathbb{R}$. -/
theorem not_primeInPrimePowerAPBound_zero (L : ℝ) : ¬ PrimeInPrimePowerAPBound 0 L := by
  rintro ⟨_, _, N₀, hN₀⟩
  obtain ⟨l, hl_prime, hl_mod, _⟩ := hN₀ (max N₀ 1) (le_max_left N₀ 1) 1 (by simp)
  rw [zero_pow (by positivity), Nat.modEq_zero_iff] at hl_mod
  exact Nat.not_prime_one (hl_mod ▸ hl_prime)

/-- Upward monotonicity of `PaperLib.Nat.PrimeInPrimePowerAPBoundAt` in $L_1 \le L_2$ for $C \ge 0$
and $p \ge 1$. -/
theorem PrimeInPrimePowerAPBoundAt.mono {C : ℝ} (hC : 0 ≤ C) {p N : ℕ} (hp : 1 ≤ p) {L₁ L₂ : ℝ}
    (hL : L₁ ≤ L₂) (h1 : PrimeInPrimePowerAPBoundAt C p N L₁) :
    PrimeInPrimePowerAPBoundAt C p N L₂ := fun a ha ↦ by
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := h1 a ha
  exact ⟨l, hl_prime, hl_mod, hl_le.trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp)
      (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg N))) hC⟩

/-- Upward monotonicity of `PaperLib.Nat.PrimeInPrimePowerAPBound` in $L_1 \le L_2$ for
$p \ge 1$. -/
theorem PrimeInPrimePowerAPBound.mono {p : ℕ} (hp : 1 ≤ p) {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂)
    (h1 : PrimeInPrimePowerAPBound p L₁) : PrimeInPrimePowerAPBound p L₂ :=
  let ⟨C, hC_pos, N₀, hN₀⟩ := h1
  ⟨C, hC_pos, N₀, fun N hN ↦ PrimeInPrimePowerAPBoundAt.mono hC_pos.le hp hL (hN₀ N hN)⟩

/-- Concrete positive-exponent witness at $(3, 4, 1 / 4)$, witnessed modulo $9$ by
$\{2, 5, 7, 13, 17, 19\}$ below $81$. -/
theorem admissiblePrimePowerAPExponentAt_three_four_quarter :
    AdmissiblePrimePowerAPExponentAt 3 4 (1 / 4) := by
  rw [admissiblePrimePowerAPExponentAt_iff, show ⌈(1 / 4 : ℝ) * ((4 : ℕ) : ℝ)⌉₊ = 1 by norm_num]
  have hfin : ∀ r < 9, r.Coprime 9 →
      ∃ l ∈ ({2, 5, 7, 13, 17, 19} : Finset ℕ), l.Prime ∧ l ≤ 81 ∧ l % 9 = r := by decide
  exact fun _ ha ↦ exists_prime_le_modEq_of_forall_lt (by decide)
    (fun r hr hrc ↦ let ⟨l, _, hp, hle, hm⟩ := hfin r hr hrc; ⟨l, hp, hle, hm⟩) ha

/-- Concrete positive-exponent witness at $(2, 6, \tau_{\mathrm{BS}})$, witnessed modulo $16$ by
$\{3, 5, 7, 11, 13, 17, 31, 41\}$ below $64$. -/
theorem admissiblePrimePowerAPExponentAt_two_six_banksShparlinskiExponent :
    AdmissiblePrimePowerAPExponentAt 2 6 banksShparlinskiExponent := by
  rw [admissiblePrimePowerAPExponentAt_iff]
  have hceil : ⌈banksShparlinskiExponent * ((6 : ℕ) : ℝ)⌉₊ = 3 := by
    rw [banksShparlinskiExponent_def, Nat.ceil_eq_iff (by decide)]; norm_num
  rw [hceil]
  have hfin : ∀ r < 16, r.Coprime 16 →
      ∃ l ∈ ({3, 5, 7, 11, 13, 17, 31, 41} : Finset ℕ), l.Prime ∧ l ≤ 64 ∧ l % 16 = r := by decide
  exact fun _ ha ↦ exists_prime_le_modEq_of_forall_lt (by decide)
    (fun r hr hrc ↦ let ⟨l, _, hp, hle, hm⟩ := hfin r hr hrc; ⟨l, hp, hle, hm⟩) ha

/-- Every $\tau \le 0$ is admissible at $p = 2$, witnessed by $K_0 = 2$ and $l = 3$. -/
theorem admissiblePrimePowerAPExponent_two_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) :
    AdmissiblePrimePowerAPExponent 2 τ := by
  refine ⟨2, by decide, fun K hK a ha ↦ ?_⟩
  have hceil : ⌈τ * (K : ℝ)⌉₊ = 0 :=
    Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hτ (Nat.cast_nonneg K))
  rw [hceil, zero_add, pow_one] at ha ⊢
  refine ⟨3, Nat.prime_three, (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hK),
    ?_⟩
  rw [Nat.ModEq]
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · exact False.elim (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp ha.symm)
      (Nat.dvd_of_mod_eq_zero h0))
  · rw [h1]

/-- Concrete unconditional witness for `PaperLib.Nat.AdmissiblePrimePowerAPExponent` at
$(2, -1)$. -/
theorem admissiblePrimePowerAPExponent_two_neg_one : AdmissiblePrimePowerAPExponent 2 (-1) :=
  admissiblePrimePowerAPExponent_two_of_nonpos (by norm_num)

/-- Non-tautology obstruction for `PaperLib.Nat.AdmissiblePrimePowerAPExponentAt` when $p \ge 2$,
$K \ge 1$, and $\tau \ge 1$. -/
theorem not_admissiblePrimePowerAPExponentAt_of_one_le {p K : ℕ} (hp : 2 ≤ p) (hK : 0 < K)
    {τ : ℝ} (hτ : 1 ≤ τ) : ¬ AdmissiblePrimePowerAPExponentAt p K τ := fun hK_adm ↦ by
  set M := ⌈τ * (K : ℝ)⌉₊
  have hKM : K ≤ M := Nat.cast_le.mp <|
    (by simpa using mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg K) :
      (K : ℝ) ≤ τ * (K : ℝ)).trans (Nat.le_ceil _)
  have hcop : (p ^ K + 1).Coprime (p ^ (M + 1)) :=
    ((Nat.coprime_pow_right_iff hK _ _).mp
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))).pow_right (M + 1)
  obtain ⟨l, _, hl_le, hl_mod⟩ := hK_adm (p ^ K + 1) hcop
  have hpow_gt : 1 < p ^ K := Nat.one_lt_pow hK.ne' (by omega)
  have ha_lt : p ^ K + 1 < p ^ (M + 1) :=
    (show p ^ K + 1 < 2 * p ^ K by omega).trans_le <| (Nat.mul_le_mul_right _ hp).trans <|
      Nat.pow_succ'.symm.trans_le (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hKM 1))
  rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega) ha_lt),
    Nat.mod_eq_of_lt ha_lt] at hl_mod
  omega

/-- Obstruction for `PaperLib.Nat.AdmissiblePrimePowerAPExponent` when $p \ge 2$ and
$\tau \ge 1$. -/
theorem not_admissiblePrimePowerAPExponent_of_one_le {p : ℕ} (hp : 2 ≤ p) {τ : ℝ} (hτ : 1 ≤ τ) :
    ¬ AdmissiblePrimePowerAPExponent p τ := fun ⟨K₀, hK₀_pos, hK₀⟩ ↦
  not_admissiblePrimePowerAPExponentAt_of_one_le hp hK₀_pos hτ (hK₀ K₀ le_rfl)

/-- Non-tautology obstruction for `PaperLib.Nat.AdmissiblePrimePowerAPExponent` at $p = 0$. -/
theorem not_admissiblePrimePowerAPExponent_zero (τ : ℝ) :
    ¬ AdmissiblePrimePowerAPExponent 0 τ := fun ⟨K₀, hK₀_pos, hK₀⟩ ↦ by
  obtain ⟨l, hl_prime, hl_le, _⟩ := hK₀ K₀ le_rfl 1 (by simp)
  rw [zero_pow hK₀_pos.ne'] at hl_le
  exact Nat.not_prime_zero (Nat.le_zero.mp hl_le ▸ hl_prime)

/-- Non-tautology obstruction for `PaperLib.Nat.BanksShparlinskiPrimeInAP` at $p = 0$. -/
theorem not_banksShparlinskiPrimeInAP_zero : ¬ BanksShparlinskiPrimeInAP 0 :=
  not_admissiblePrimePowerAPExponent_zero banksShparlinskiExponent

/-- Downward antitonicity of `PaperLib.Nat.AdmissiblePrimePowerAPExponentAt` in
$\tau_1 \le \tau_2$. -/
theorem AdmissiblePrimePowerAPExponentAt.anti {p K : ℕ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (h2 : AdmissiblePrimePowerAPExponentAt p K τ₂) :
    AdmissiblePrimePowerAPExponentAt p K τ₁ := fun a ha ↦ by
  have hM : ⌈τ₁ * (K : ℝ)⌉₊ ≤ ⌈τ₂ * (K : ℝ)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg K))
  have ha_p : a.Coprime p := (Nat.coprime_pow_right_iff (Nat.succ_pos _) a p).mp ha
  obtain ⟨l, hl_prime, hl_le, hl_mod⟩ := h2 a (ha_p.pow_right _)
  exact ⟨l, hl_prime, hl_le, hl_mod.of_dvd (Nat.pow_dvd_pow p (Nat.add_le_add_right hM 1))⟩

/-- Downward antitonicity of `PaperLib.Nat.AdmissiblePrimePowerAPExponent` in
$\tau_1 \le \tau_2$. -/
theorem AdmissiblePrimePowerAPExponent.anti {p : ℕ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (h2 : AdmissiblePrimePowerAPExponent p τ₂) : AdmissiblePrimePowerAPExponent p τ₁ :=
  h2.imp fun _ ⟨hpos, hK₀⟩ ↦ ⟨hpos, fun K hK ↦ AdmissiblePrimePowerAPExponentAt.anti hτ (hK₀ K hK)⟩

/-- Under `PaperLib.Nat.BanksShparlinskiPrimeInAP` at $p$, every $\tau \le \tau_{\mathrm{BS}}$ is
admissible at $p$. -/
theorem admissiblePrimePowerAPExponent_of_banksShparlinskiPrimeInAP {p : ℕ}
    (hBS : BanksShparlinskiPrimeInAP p) {τ : ℝ} (hτ : τ ≤ banksShparlinskiExponent) :
    AdmissiblePrimePowerAPExponent p τ := hBS.anti hτ

end WitnessesAndMonotonicity

/-! ### Admissible Exponent Reductions and Prime $p$-adic Unit Approximation -/

section ReductionsAndPadicApproximation

/-- Under `PaperLib.Nat.PrimeInAPBound` at exponent $L$, `PaperLib.Nat.PrimeInPrimePowerAPBound`
holds at $(p, L)$ for every integer $p \ge 2$. -/
theorem primeInPrimePowerAPBound_of_primeInAPBound {p : ℕ} (hp : 2 ≤ p) {L : ℝ}
    (hAP : PrimeInAPBound L) : PrimeInPrimePowerAPBound p L := by
  rcases hAP with ⟨C, hC_pos, Q₀, hQ₀⟩
  refine ⟨C, hC_pos, Q₀, fun N hN a ha ↦ ?_⟩
  have hq : Q₀ ≤ p ^ N :=
    hN.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hp N))
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ := hQ₀ (p ^ N) hq a ha
  refine ⟨l, hl_prime, hl_mod, hl_le.trans_eq ?_⟩
  congr 1
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]

/-- Unconditional existence of a general-modulus Linnik exponent $L > 1$ (from
`ClassFieldHecke.Linnik.Theorem` under standard Lean axioms). -/
theorem exists_primeInAPBound : ∃ L : ℝ, 1 < L ∧ PrimeInAPBound L := by
  obtain ⟨L, hL, C, hC_pos, hmain⟩ := _root_.Nat.exists_prime_modEq_le_rpow
  exact ⟨L, hL, C, hC_pos, 1, fun _ hq _ ha ↦ hmain hq ha⟩

/-- Unconditional existence of a prime-power Linnik exponent $L > 1$ for every radix $p \ge 2$
under standard Lean axioms. -/
theorem exists_primeInPrimePowerAPBound {p : ℕ} (hp : 2 ≤ p) :
    ∃ L : ℝ, 1 < L ∧ PrimeInPrimePowerAPBound p L := by
  obtain ⟨L, hL, hAP⟩ := exists_primeInAPBound
  exact ⟨L, hL, primeInPrimePowerAPBound_of_primeInAPBound hp hAP⟩

section PrimeRadix

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `PaperLib.Nat.PrimeInPrimePowerAPBound` holds at a prime $p$ with $L > 0$, then every real
exponent $0 < \tau < 1 / L$ is an admissible prime-power progression exponent at $p$. -/
theorem admissiblePrimePowerAPExponent_of_primeInPrimePowerAPBound {L τ : ℝ} (hL : 0 < L)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / L) (hBound : PrimeInPrimePowerAPBound p L) :
    AdmissiblePrimePowerAPExponent p τ := by
  rcases hBound with ⟨C, hC_pos, N₀, hN₀⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.out.pos
  have hp_two : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.out.two_le
  set δ : ℝ := 1 - L * τ
  have hδ : 0 < δ := sub_pos.mpr (by linarith [(lt_div_iff₀ hL).mp hτ_lt])
  set M : ℝ := C * (p : ℝ) ^ (2 * L)
  have hM_pos : 0 < M := mul_pos hC_pos (Real.rpow_pos_of_pos hp_pos _)
  set K₁ := ⌈(N₀ : ℝ) / τ⌉₊
  set K₂ := ⌈(M + 1) / δ⌉₊
  refine ⟨max (max K₁ K₂) 1, by positivity, fun K hK a ha ↦ ?_⟩
  have hK₁ : (N₀ : ℝ) / τ ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left K₁ K₂).trans ((le_max_left _ 1).trans hK)))
  have hN_real : (N₀ : ℝ) ≤ (⌈τ * (K : ℝ)⌉₊ : ℝ) :=
    (((div_le_iff₀ hτ_pos).mp hK₁).trans_eq (mul_comm _ _)).trans (Nat.le_ceil _)
  obtain ⟨l, hl_prime, hl_mod, hl_le⟩ :=
    hN₀ (⌈τ * (K : ℝ)⌉₊ + 1) ((Nat.cast_le.mp hN_real).trans (Nat.le_succ _)) a ha
  refine ⟨l, hl_prime, ?_, hl_mod⟩
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hτ_pos.le (Nat.cast_nonneg K))).le
  have hM1 : ((⌈τ * (K : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ τ * (K : ℝ) + 2 := by push_cast; linarith
  have hmul : L * ((⌈τ * (K : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * L + L * τ * (K : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM1 hL.le
    linarith
  have hl_le_M : (l : ℝ) ≤ M * (p : ℝ) ^ (L * τ * (K : ℝ)) := by
    calc (l : ℝ)
        ≤ C * (p : ℝ) ^ (L * ((⌈τ * (K : ℝ)⌉₊ + 1 : ℕ) : ℝ)) := hl_le
      _ ≤ C * (p : ℝ) ^ (2 * L + L * τ * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_one hmul) hC_pos.le
      _ = M * (p : ℝ) ^ (L * τ * (K : ℝ)) := by
          rw [Real.rpow_add hp_pos, ← mul_assoc]
  have hK₂ : (M + 1) / δ ≤ (K : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right K₁ K₂).trans ((le_max_left _ 1).trans hK)))
  have hδK : M + 1 ≤ δ * (K : ℝ) := by
    linarith [(div_le_iff₀ hδ).mp hK₂]
  set m := Nat.floor (δ * (K : ℝ))
  have hm_gt : M < (m : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (δ * (K : ℝ))
    linarith
  have hm_le : (m : ℝ) ≤ δ * (K : ℝ) := Nat.floor_le (by linarith)
  have hM_le_pow : M ≤ (p : ℝ) ^ (δ * (K : ℝ)) := by
    have hm_lt_two_pow : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    have htwo_le_p : ((2 ^ m : ℕ) : ℝ) ≤ (p : ℝ) ^ (m : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) hp_two m
    have hp_m_le : (p : ℝ) ^ (m : ℝ) ≤ (p : ℝ) ^ (δ * (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp_one hm_le
    linarith
  have hpow : (l : ℝ) ≤ ((p ^ K : ℕ) : ℝ) := by
    calc (l : ℝ)
        ≤ M * (p : ℝ) ^ (L * τ * (K : ℝ)) := hl_le_M
      _ ≤ (p : ℝ) ^ (δ * (K : ℝ)) * (p : ℝ) ^ (L * τ * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_le_pow (Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (δ * (K : ℝ) + L * τ * (K : ℝ)) := (Real.rpow_add hp_pos _ _).symm
      _ = (p : ℝ) ^ (K : ℝ) := by congr 1; simp only [δ]; ring
      _ = ((p ^ K : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
  exact Nat.cast_le.mp hpow

/-- Under `PaperLib.Nat.PrimeInAPBound` with $L > 0$, every $0 < \tau < 1 / L$ is admissible at
any prime $p$. -/
theorem admissiblePrimePowerAPExponent_of_primeInAPBound {L τ : ℝ} (hL : 0 < L)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / L) (hAP : PrimeInAPBound L) :
    AdmissiblePrimePowerAPExponent p τ :=
  admissiblePrimePowerAPExponent_of_primeInPrimePowerAPBound hL hτ_pos hτ_lt
    (primeInPrimePowerAPBound_of_primeInAPBound hp.out.two_le hAP)

/-- Unconditional existence of a strictly positive admissible prime-power progression exponent
$\tau > 0$ at any prime $p$ under standard Lean axioms. -/
theorem exists_admissiblePrimePowerAPExponent_pos :
    ∃ τ : ℝ, 0 < τ ∧ AdmissiblePrimePowerAPExponent p τ := by
  obtain ⟨L, hL, hAP⟩ := exists_primeInAPBound
  have hL_pos : 0 < L := lt_trans zero_lt_one hL
  refine ⟨1 / (2 * L), by positivity,
    admissiblePrimePowerAPExponent_of_primeInAPBound hL_pos (by positivity) ?_ hAP⟩
  rw [div_lt_div_iff₀ (by positivity) hL_pos]
  linarith

/-- Pointwise prime $p$-adic unit approximation: if
`PaperLib.Nat.AdmissiblePrimePowerAPExponentAt` holds at $(p, K, \tau)$ with $\tau \ge 0$, then
for every $\alpha \in U_p$ there exists a prime $l \le p^K$ with
$l \equiv u_{\lceil \tau K \rceil_+}(\alpha) \pmod{p^{\lceil \tau K \rceil_+ + 1}}$ and
$\|(l : \mathbb{Z}_p)\alpha\|_{\mathrm{frac}, p} < l^{-\tau}$. -/
theorem exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponentAt {α : ℤ_[p]}
    (hα : α ∈ PaperLib.PadicInt.unitSet p) {K : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hAdm : AdmissiblePrimePowerAPExponentAt p K τ) :
    ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧
      l ≡ PaperLib.PadicInt.invAppr α ⌈τ * (K : ℝ)⌉₊ [MOD p ^ (⌈τ * (K : ℝ)⌉₊ + 1)] ∧
      PaperLib.PadicInt.fracNorm ((l : ℤ_[p]) * α) < (l : ℝ) ^ (-τ) := by
  obtain ⟨l, hl_prime, hl_le, hl_mod⟩ := hAdm (PaperLib.PadicInt.invAppr α ⌈τ * (K : ℝ)⌉₊)
    (PaperLib.PadicInt.coprime_invAppr_pow_of_mem_unitSet hα ⌈τ * (K : ℝ)⌉₊)
  exact ⟨l, hl_prime, hl_le, hl_mod,
    PaperLib.PadicInt.fracNorm_natCast_mul_lt_rpow_neg_of_modEq_invAppr
      hα hτ hl_prime.one_le hl_le hl_mod⟩

/-- Asymptotic prime $p$-adic unit approximation: if $\tau \ge 0$ is admissible at $p$, some
$K_0 > 0$ ensures that for all $K \ge K_0$ and $\alpha \in U_p$, a prime $l \le p^K$ satisfies
$\|(l : \mathbb{Z}_p)\alpha\|_{\mathrm{frac}, p} < l^{-\tau}$. -/
theorem exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponent {τ : ℝ} (hτ : 0 ≤ τ)
    (hAdm : AdmissiblePrimePowerAPExponent p τ) :
    ∃ K₀ > (0 : ℕ), ∀ K ≥ K₀, ∀ α ∈ PaperLib.PadicInt.unitSet p,
      ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧
        PaperLib.PadicInt.fracNorm ((l : ℤ_[p]) * α) < (l : ℝ) ^ (-τ) := by
  rcases hAdm with ⟨K₀, hK₀_pos, hK₀⟩
  refine ⟨K₀, hK₀_pos, fun K hK α hα ↦ ?_⟩
  obtain ⟨l, hl_prime, hl_le, _, hl_frac⟩ :=
    exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponentAt hα hτ (hK₀ K hK)
  exact ⟨l, hl_prime, hl_le, hl_frac⟩

/-- Prime $p$-adic unit approximation under `PaperLib.Nat.BanksShparlinskiPrimeInAP`: for
$\alpha \in U_p$ and $K \ge K_0(p)$, some prime $l \le p^K$ satisfies
$\|(l : \mathbb{Z}_p)\alpha\|_{\mathrm{frac}, p} < l^{-\tau_{\mathrm{BS}}}$. -/
theorem exists_prime_fracNorm_lt_rpow_neg_of_banksShparlinskiPrimeInAP {α : ℤ_[p]}
    (hα : α ∈ PaperLib.PadicInt.unitSet p) (hBS : BanksShparlinskiPrimeInAP p) {K : ℕ}
    (hK : banksShparlinskiThreshold hBS ≤ K) :
    ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧
      PaperLib.PadicInt.fracNorm ((l : ℤ_[p]) * α) < (l : ℝ) ^ (-banksShparlinskiExponent) := by
  obtain ⟨l, hp, hle, _, hf⟩ :=
    exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponentAt hα
      banksShparlinskiExponent_pos.le
      (admissiblePrimePowerAPExponentAt_of_banksShparlinskiThreshold_le hBS hK)
  exact ⟨l, hp, hle, hf⟩

/-- Prime $p$-adic unit approximation under `PaperLib.Nat.PrimeInAPBound` with $L > 0$: for
$0 < \tau < 1 / L$, some $K_0 > 0$ ensures that for all $K \ge K_0$ and $\alpha \in U_p$, a prime
$l \le p^K$ satisfies $\|(l : \mathbb{Z}_p)\alpha\|_{\mathrm{frac}, p} < l^{-\tau}$. -/
theorem exists_prime_fracNorm_lt_rpow_neg_of_primeInAPBound {L τ : ℝ} (hL : 0 < L)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / L) (hAP : PrimeInAPBound L) :
    ∃ K₀ > (0 : ℕ), ∀ K ≥ K₀, ∀ α ∈ PaperLib.PadicInt.unitSet p,
      ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧
        PaperLib.PadicInt.fracNorm ((l : ℤ_[p]) * α) < (l : ℝ) ^ (-τ) :=
  exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponent (p := p) hτ_pos.le
    (admissiblePrimePowerAPExponent_of_primeInAPBound hL hτ_pos hτ_lt hAP)

/-- Unconditional prime $p$-adic unit approximation under standard Lean axioms: for every prime $p$,
there exist $\tau > 0$ and $K_0 > 0$ such that for all $K \ge K_0$ and $\alpha \in U_p$, some prime
$l \le p^K$ satisfies $\|(l : \mathbb{Z}_p)\alpha\|_{\mathrm{frac}, p} < l^{-\tau}$. -/
theorem exists_prime_fracNorm_lt_rpow_neg :
    ∃ τ : ℝ, 0 < τ ∧ ∃ K₀ > (0 : ℕ), ∀ K ≥ K₀, ∀ α ∈ PaperLib.PadicInt.unitSet p,
      ∃ l : ℕ, l.Prime ∧ l ≤ p ^ K ∧
        PaperLib.PadicInt.fracNorm ((l : ℤ_[p]) * α) < (l : ℝ) ^ (-τ) := by
  obtain ⟨τ, hτ, hAdm⟩ := exists_admissiblePrimePowerAPExponent_pos (p := p)
  exact ⟨τ, hτ, exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponent hτ.le hAdm⟩

end PrimeRadix

/-- Unconditional $2$-adic prime unit approximation at $K = 6$: for every $2$-adic unit
$\alpha \in U_2 = \mathbb{Z}_2 \setminus 2\mathbb{Z}_2$, there exists a prime $l \le 64$ such that
$\|(l : \mathbb{Z}_2)\alpha\|_{\mathrm{frac}, 2} < l^{-\tau_{\mathrm{BS}}}$. -/
theorem exists_prime_le_sixty_four_fracNorm_lt_banksShparlinski {α : ℤ_[2]}
    (hα : α ∈ PaperLib.PadicInt.unitSet 2) :
    ∃ l : ℕ, l.Prime ∧ l ≤ 64 ∧
      PaperLib.PadicInt.fracNorm ((l : ℤ_[2]) * α) < (l : ℝ) ^ (-banksShparlinskiExponent) := by
  obtain ⟨l, hp, hle, _, hf⟩ :=
    exists_prime_fracNorm_lt_rpow_neg_of_admissiblePrimePowerAPExponentAt hα
      banksShparlinskiExponent_pos.le
      admissiblePrimePowerAPExponentAt_two_six_banksShparlinskiExponent
  exact ⟨l, hp, by simpa using hle, hf⟩

end ReductionsAndPadicApproximation

end PaperLib.Nat
