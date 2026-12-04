/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Primorial
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.RadicalNormBound
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SpinorHeckeFree

import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Squarefree-Radical and Conductor Polynomial Bounds for Genus-$2$ Siegel Eigenpackets

Develops the exact arithmetic of the squarefree radical
$\mathrm{rad}(n) = \prod_{p \in \mathrm{primeFactors}(n)} p$, prime-power invariance
$\mathrm{rad}(a^k) = \mathrm{rad}(a)$ ($k \ge 1$), level-raising and Taylor--Wiles auxiliary
prime polynomial envelopes, Tsushima-type total coefficient-field degree composition, Klingen
and Yoshida conductor domination ($N M$, $4 N^2 M$, and $2^r N^a M^b$), and Hida congruence
colength polynomial bounds in `ℕ∞` (with strict finiteness `< ⊤`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `siegelRad`: squarefree radical $\mathrm{rad}(n) = \prod_{p \in \mathrm{primeFactors}(n)} p$,
  definitionally agreeing with `RadicalNormBound.natSquarefreeRadical`.
* `condBoundRadConst`, `condBoundRadExp`, `condBoundDegConst`, `condBoundDegExp`: explicit
  universal polynomial envelope constants and exponents ($\ge 1$) for radicals and total
  coefficient-field degrees.

## Main results

* `siegelRad_eq_natSquarefreeRadical`, `siegelRad_pos`, `siegelRad_prime`, `siegelRad_prime_pow`,
  `siegelRad_dvd_self`, `siegelRad_le_self`, `siegelRad_squarefree`, `siegelRad_idempotent`:
  foundational arithmetic of `siegelRad`.
* `siegelRad_mul_dvd`, `siegelRad_mul_le`, `siegelRad_mul_eq_of_coprime`, `siegelRad_pow`,
  `siegelRad_finset_prod_dvd`, `siegelRad_two_mul_dvd_of_dvd_pow`: submultiplicativity,
  coprime multiplicativity, prime-power invariance, and level-raising prime-support divisibility.
* `condBound_radical_aux_support`, `condBound_radical_poly_envelope`,
  `condBound_radical_poly_envelope_of_pow_dvd`: explicit universal polynomial radical bounds under
  level-raising, character conductors, discriminant factors, and at most $k$ auxiliary primes.
* `condBound_tsushima_degree_envelope`, `condBound_hidaCongruence_poly_envelope`: composition of
  Tsushima-type dimension bounds with polynomial level and weight bounds, yielding total
  coefficient-field degree bounds, integral Hecke algebra rank bounds, and strict finite (`< ⊤`)
  universal polynomial Hida congruence colength bounds.
* `condBound_klingen_yoshida_conductors`: exact domination for $N_{\mathrm{pkt}} = N M$,
  $N_{\mathrm{pkt}} = 4 N^2 M$, and $N_{\mathrm{pkt}} = 2^r N^a M^b$.
* `condBound_ground_realization_N12_M5_m2`, `condBound_sharpness_pow_and_primorial`: concrete
  computations at $N = 12, M = 5, m = 2$ and sharpness proving unbounded prime powers preserve
  $\mathrm{rad}(N^k) = \mathrm{rad}(N)$ while the primorial $\prod_{p \le x} p$ exceeds every
  polynomial $C x^B$.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, Chapters I and XXII.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter I.
* R. Tsushima, *An explicit dimension formula for the spaces of generalized automorphic forms
  with respect to $\mathrm{Sp}(2, \mathbb{Z})$*, Proc. Japan Acad. Ser. A Math. Sci. **59**
  (1983), 139--142.
* H. Hida, *Modular Forms and Galois Cohomology*, Cambridge Stud. Adv. Math. **69**, Cambridge
  University Press, 2000.
-/

public section

open Finset NumberField
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.LyingSatakeLift
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.RadicalNormBound
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SpinorHeckeFree
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Squarefree-Radical Arithmetic, Multiplicativity, and Prime-Power Invariance -/

section SquarefreeRadicalArithmetic

/-- Squarefree radical $\mathrm{rad}(n) = \prod_{p \in \mathrm{primeFactors}(n)} p$ of a natural
number $n$ (equal to $1$ at $n \in \{0, 1\}$). -/
@[expose]
def siegelRad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Definitional identity between `siegelRad` and `RadicalNormBound.natSquarefreeRadical`. -/
theorem siegelRad_eq_natSquarefreeRadical (n : ℕ) :
    siegelRad n = natSquarefreeRadical n :=
  rfl

/-- `siegelRad 0 = 1`. -/
@[simp]
theorem siegelRad_zero : siegelRad 0 = 1 := by
  simp [siegelRad]

/-- `siegelRad 1 = 1`. -/
@[simp]
theorem siegelRad_one : siegelRad 1 = 1 := by
  simp [siegelRad]

/-- For every natural number $n$, `0 < siegelRad n`. -/
theorem siegelRad_pos (n : ℕ) : 0 < siegelRad n :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

/-- For every prime $p$, `siegelRad p = p`. -/
@[simp]
theorem siegelRad_prime {p : ℕ} (hp : p.Prime) : siegelRad p = p := by
  simp [siegelRad, hp.primeFactors]

/-- Prime-power evaluation: for every prime $p$ and $k \ge 1$, `siegelRad (p ^ k) = p`. -/
theorem siegelRad_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    siegelRad (p ^ k) = p := by
  rw [siegelRad, Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]

/-- Prime factors of a product of distinct primes equal the underlying finset of primes. -/
private theorem siegelRad_primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ t, p) ≠ 0 :=
      (Finset.prod_pos fun p hp ↦ (ht p hp).pos).ne'
    rw [Finset.prod_insert hat, Nat.primeFactors_mul ha.ne_zero hprod_ne, ha.primeFactors,
      ih ht, Finset.singleton_union]

/-- Every product of distinct primes is squarefree. -/
private theorem siegelRad_squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_primes ha (ht p hp)).mpr fun h ↦ hat (h ▸ hp)
    rw [Finset.prod_insert hat]
    exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih ht⟩

/-- The prime factors of `siegelRad n` coincide with `n.primeFactors`. -/
@[simp]
theorem siegelRad_primeFactors (n : ℕ) : (siegelRad n).primeFactors = n.primeFactors :=
  siegelRad_primeFactors_prod_primes fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

/-- For every $n \in \mathbb{N}$, `siegelRad n` is squarefree. -/
theorem siegelRad_squarefree (n : ℕ) : Squarefree (siegelRad n) :=
  siegelRad_squarefree_prod_primes fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

/-- Idempotence of the squarefree radical: `siegelRad (siegelRad n) = siegelRad n`. -/
@[simp]
theorem siegelRad_idempotent (n : ℕ) : siegelRad (siegelRad n) = siegelRad n := by
  rw [siegelRad, siegelRad_primeFactors, ← siegelRad]

/-- `siegelRad n ∣ n` for every $n \in \mathbb{N}$, and `siegelRad n ≤ n` for $n \ge 1$. -/
theorem siegelRad_dvd_self (n : ℕ) : siegelRad n ∣ n := by
  exact Nat.prod_primeFactors_dvd n

/-- Upper bound `siegelRad n ≤ n` for every positive integer $n \ge 1$. -/
theorem siegelRad_le_self {n : ℕ} (hn : 1 ≤ n) : siegelRad n ≤ n :=
  Nat.le_of_dvd (by omega) (siegelRad_dvd_self n)

/-- Prime-support inclusion implies divisibility and inequality of squarefree radicals. -/
theorem siegelRad_dvd_of_primeFactors_subset {a b : ℕ} (h : a.primeFactors ⊆ b.primeFactors) :
    siegelRad a ∣ siegelRad b :=
  Finset.prod_dvd_prod_of_subset _ _ id h

/-- Prime-support inclusion implies inequality `siegelRad a ≤ siegelRad b`. -/
theorem siegelRad_le_of_primeFactors_subset {a b : ℕ} (h : a.primeFactors ⊆ b.primeFactors) :
    siegelRad a ≤ siegelRad b :=
  Nat.le_of_dvd (siegelRad_pos b) (siegelRad_dvd_of_primeFactors_subset h)

/-- Divisibility monotonicity: if $a \mid b$ with $b \ne 0$, then
`siegelRad a ∣ siegelRad b` and `siegelRad a ≤ siegelRad b`. -/
theorem siegelRad_dvd_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    siegelRad a ∣ siegelRad b :=
  siegelRad_dvd_of_primeFactors_subset (Nat.primeFactors_mono hab hb)

/-- Order monotonicity under divisibility when $b \ne 0$. -/
theorem siegelRad_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    siegelRad a ≤ siegelRad b :=
  Nat.le_of_dvd (siegelRad_pos b) (siegelRad_dvd_of_dvd hb hab)

/-- Submultiplicativity (divisibility): `siegelRad (a * b) ∣ siegelRad a * siegelRad b` for all
$a, b \in \mathbb{N}$. -/
theorem siegelRad_mul_dvd (a b : ℕ) : siegelRad (a * b) ∣ siegelRad a * siegelRad b := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hsub : (a * b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    rw [Nat.primeFactors_mul ha hb]
  have h1 : siegelRad (a * b) ∣ ∏ p ∈ a.primeFactors ∪ b.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  have h2 : (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) ∣ siegelRad a * siegelRad b := by
    have hunion := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
    exact ⟨∏ p ∈ a.primeFactors ∩ b.primeFactors, p, hunion.symm⟩
  exact dvd_trans h1 h2

/-- Submultiplicativity (inequality): `siegelRad (a * b) ≤ siegelRad a * siegelRad b` for all
$a, b \in \mathbb{N}$. -/
theorem siegelRad_mul_le (a b : ℕ) : siegelRad (a * b) ≤ siegelRad a * siegelRad b :=
  Nat.le_of_dvd (Nat.mul_pos (siegelRad_pos a) (siegelRad_pos b)) (siegelRad_mul_dvd a b)

/-- Coprime multiplicativity: if $\gcd(a, b) = 1$, then
`siegelRad (a * b) = siegelRad a * siegelRad b`. -/
theorem siegelRad_mul_eq_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    siegelRad (a * b) = siegelRad a * siegelRad b := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa [Nat.Coprime] using h
    subst hb; simp
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa [Nat.Coprime] using h
    subst ha1; simp
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hp := Nat.prime_of_mem_primeFactors hpa
    have hdvd : p ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [h.gcd_eq_one] at hdvd
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  rw [siegelRad, Nat.primeFactors_mul ha hb, Finset.prod_union hdisj, ← siegelRad, ← siegelRad]

/-- **Prime-Power Invariance**: raising a level $a \mapsto a^k$ ($k \ge 1$) never changes the
squarefree radical: `siegelRad (a ^ k) = siegelRad a`. -/
theorem siegelRad_pow {a k : ℕ} (hk : 1 ≤ k) : siegelRad (a ^ k) = siegelRad a := by
  rw [siegelRad, Nat.primeFactors_pow a (by omega), ← siegelRad]

/-- Finite-product submultiplicativity (divisibility and inequality) for `siegelRad`. -/
theorem siegelRad_finset_prod_dvd {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    siegelRad (∏ i ∈ s, f i) ∣ ∏ i ∈ s, siegelRad (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact dvd_trans (siegelRad_mul_dvd (f a) (∏ i ∈ t, f i)) (mul_dvd_mul_left _ ih)

/-- Finite-product submultiplicativity (inequality) for `siegelRad`. -/
theorem siegelRad_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    siegelRad (∏ i ∈ s, f i) ≤ ∏ i ∈ s, siegelRad (f i) :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ siegelRad_pos (f i)) (siegelRad_finset_prod_dvd s f)

/-- **Level-Raising / Character-Conductor Prime-Support Bound**: whenever $N_{\mathrm{pkt}} \mid
(2 N M)^c$ ($N, M \ge 1$, any $c \in \mathbb{N}$), we have both
`siegelRad (2 * N_pkt) ∣ 2 * siegelRad N * siegelRad M` and
`siegelRad (2 * N_pkt) ≤ 2 * siegelRad N * siegelRad M`. -/
theorem siegelRad_two_mul_of_dvd_pow {N M N_pkt c : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hdvd : N_pkt ∣ (2 * N * M) ^ c) :
    siegelRad (2 * N_pkt) ∣ 2 * siegelRad N * siegelRad M ∧
      siegelRad (2 * N_pkt) ≤ 2 * siegelRad N * siegelRad M := by
  have h2NM_ne : 2 * N * M ≠ 0 := by positivity
  have h2_dvd : 2 ∣ 2 * N * M := ⟨N * M, by ring⟩
  have hmul_dvd : 2 * N_pkt ∣ (2 * N * M) ^ (c + 1) := by
    rw [pow_succ']
    exact mul_dvd_mul h2_dvd hdvd
  have hpow_ne : (2 * N * M) ^ (c + 1) ≠ 0 := pow_ne_zero (c + 1) h2NM_ne
  have h1 : siegelRad (2 * N_pkt) ∣ siegelRad ((2 * N * M) ^ (c + 1)) :=
    siegelRad_dvd_of_dvd hpow_ne hmul_dvd
  rw [siegelRad_pow (by omega : 1 ≤ c + 1)] at h1
  have h2 : siegelRad (2 * N * M) ∣ 2 * siegelRad N * siegelRad M := by
    have hA := siegelRad_mul_dvd (2 * N) M
    have hB := siegelRad_mul_dvd 2 N
    rw [siegelRad_prime Nat.prime_two] at hB
    exact dvd_trans hA (mul_dvd_mul_right hB (siegelRad M))
  have hfin : siegelRad (2 * N_pkt) ∣ 2 * siegelRad N * siegelRad M := dvd_trans h1 h2
  have hpos : 0 < 2 * siegelRad N * siegelRad M :=
    Nat.mul_pos (Nat.mul_pos (by decide) (siegelRad_pos N)) (siegelRad_pos M)
  exact ⟨hfin, Nat.le_of_dvd hpos hfin⟩

end SquarefreeRadicalArithmetic

/-! ### 2. Polynomial Envelopes Under Level-Raising, Auxiliary Primes, and Tsushima Bounds -/

section PolynomialEnvelopes

/-- Explicit universal radical envelope constant $2 C_N C_M C_1^k$. -/
@[expose]
def condBoundRadConst (C_N C_M C₁ k : ℕ) : ℕ :=
  2 * C_N * C_M * C₁ ^ k

/-- Explicit universal radical envelope exponent $\max(1, B_N + B_M + k B_1)$. -/
@[expose]
def condBoundRadExp (B_N B_M B₁ k : ℕ) : ℕ :=
  max 1 (B_N + B_M + k * B₁)

/-- Explicit universal degree envelope constant $C_{\mathrm{dim}} C_{\mathrm{lvl}}^a
C_{\mathrm{wt}}^b$. -/
@[expose]
def condBoundDegConst (C_dim C_lvl C_wt a b : ℕ) : ℕ :=
  C_dim * C_lvl ^ a * C_wt ^ b

/-- Explicit universal degree envelope exponent $\max(1, a B_{\mathrm{lvl}} + b B_{\mathrm{wt}})$.
-/
@[expose]
def condBoundDegExp (B_lvl B_wt a b : ℕ) : ℕ :=
  max 1 (a * B_lvl + b * B_wt)

/-- Prime-support radical splitting over base primes `(2 * N * M).primeFactors` and an auxiliary
finite set `Q` of level-raising / Taylor--Wiles primes. -/
theorem condBound_radical_aux_support {N M N_pkt : ℕ} {Q : Finset ℕ}
    (hsupp : (2 * N_pkt).primeFactors ⊆ (2 * N * M).primeFactors ∪ Q)
    (hQpos : ∀ q ∈ Q, 1 ≤ q) :
    siegelRad (2 * N_pkt) ∣ 2 * siegelRad N * siegelRad M * (∏ q ∈ Q, q) ∧
      siegelRad (2 * N_pkt) ≤ 2 * siegelRad N * siegelRad M * (∏ q ∈ Q, q) := by
  classical
  have h1 : siegelRad (2 * N_pkt) ∣ ∏ p ∈ (2 * N * M).primeFactors ∪ Q, p :=
    Finset.prod_dvd_prod_of_subset _ _ id hsupp
  have h2 : (∏ p ∈ (2 * N * M).primeFactors ∪ Q, p) ∣
      siegelRad (2 * N * M) * (∏ q ∈ Q, q) := by
    have hu := Finset.prod_union_inter (s₁ := (2 * N * M).primeFactors) (s₂ := Q) (f := id)
    exact ⟨∏ p ∈ (2 * N * M).primeFactors ∩ Q, p, hu.symm⟩
  have h3 : siegelRad (2 * N * M) ∣ 2 * siegelRad N * siegelRad M := by
    have hA := siegelRad_mul_dvd (2 * N) M
    have hB := siegelRad_mul_dvd 2 N
    rw [siegelRad_prime Nat.prime_two] at hB
    exact dvd_trans hA (mul_dvd_mul_right hB (siegelRad M))
  have hdvd : siegelRad (2 * N_pkt) ∣ 2 * siegelRad N * siegelRad M * (∏ q ∈ Q, q) :=
    dvd_trans h1 (dvd_trans h2 (mul_dvd_mul_right h3 _))
  have hQprod_pos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq ↦ hQpos q hq
  have hpos : 0 < 2 * siegelRad N * siegelRad M * (∏ q ∈ Q, q) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (siegelRad_pos N)) (siegelRad_pos M))
      hQprod_pos
  exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩

/-- **Universal Polynomial Radical Envelope with Auxiliary Level-Raising / Taylor--Wiles Primes**:
if $(2 N_{\mathrm{pkt}})$ is supported on primes dividing $2 N M$ together with a set $Q$ of at
most $k$ auxiliary primes each bounded by $C_1 P^{B_1}$, and $\mathrm{rad}(N) \le C_N P^{B_N}$,
$\mathrm{rad}(M) \le C_M P^{B_M}$ ($P \ge 1$), then
`siegelRad (2 * N_pkt) ≤ C_rad * P ^ B_rad` with explicit universal constants
`C_rad = condBoundRadConst C_N C_M C₁ k ≥ 1` and `B_rad = condBoundRadExp B_N B_M B₁ k ≥ 1`. -/
theorem condBound_radical_poly_envelope {N M N_pkt P C_N B_N C_M B_M C₁ B₁ k : ℕ}
    {Q : Finset ℕ} (hP : 1 ≤ P) (hCN : 1 ≤ C_N) (hCM : 1 ≤ C_M) (hC1 : 1 ≤ C₁)
    (hQcard : Q.card ≤ k) (hQpos : ∀ q ∈ Q, 1 ≤ q) (hQle : ∀ q ∈ Q, q ≤ C₁ * P ^ B₁)
    (hsupp : (2 * N_pkt).primeFactors ⊆ (2 * N * M).primeFactors ∪ Q)
    (hNrad : siegelRad N ≤ C_N * P ^ B_N) (hMrad : siegelRad M ≤ C_M * P ^ B_M) :
    1 ≤ condBoundRadConst C_N C_M C₁ k ∧
      1 ≤ condBoundRadExp B_N B_M B₁ k ∧
      siegelRad (2 * N_pkt) ≤
        condBoundRadConst C_N C_M C₁ k * P ^ condBoundRadExp B_N B_M B₁ k := by
  have hCrad_pos : 1 ≤ condBoundRadConst C_N C_M C₁ k := by
    unfold condBoundRadConst
    have hpow : 1 ≤ C₁ ^ k := Nat.one_le_pow k C₁ hC1
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hCN) hCM) hpow
  have hBrad_pos : 1 ≤ condBoundRadExp B_N B_M B₁ k := le_max_left 1 _
  have hbase := (condBound_radical_aux_support hsupp hQpos).2
  have hQprod_le : (∏ q ∈ Q, q) ≤ (C₁ * P ^ B₁) ^ k := by
    calc ∏ q ∈ Q, q
        ≤ ∏ _q ∈ Q, (C₁ * P ^ B₁) := Finset.prod_le_prod fun q hq ↦ hQle q hq
      _ = (C₁ * P ^ B₁) ^ Q.card := Finset.prod_const _
      _ ≤ (C₁ * P ^ B₁) ^ k :=
          Nat.pow_le_pow_right (Nat.mul_pos hC1 (Nat.one_le_pow B₁ P hP)) hQcard
  have hQprod_exp : (C₁ * P ^ B₁) ^ k = C₁ ^ k * P ^ (k * B₁) := by
    rw [mul_pow, ← pow_mul, mul_comm B₁ k]
  have hmul_le : 2 * siegelRad N * siegelRad M * (∏ q ∈ Q, q) ≤
      2 * (C_N * P ^ B_N) * (C_M * P ^ B_M) * (C₁ ^ k * P ^ (k * B₁)) := by
    rw [← hQprod_exp]
    have h1 : 2 * siegelRad N ≤ 2 * (C_N * P ^ B_N) := Nat.mul_le_mul_left 2 hNrad
    have h2 : 2 * siegelRad N * siegelRad M ≤ 2 * (C_N * P ^ B_N) * (C_M * P ^ B_M) :=
      Nat.mul_le_mul h1 hMrad
    exact Nat.mul_le_mul h2 hQprod_le
  have hrearr : 2 * (C_N * P ^ B_N) * (C_M * P ^ B_M) * (C₁ ^ k * P ^ (k * B₁)) =
      condBoundRadConst C_N C_M C₁ k * P ^ (B_N + B_M + k * B₁) := by
    unfold condBoundRadConst
    rw [pow_add, pow_add]
    ring
  have hpow_max : P ^ (B_N + B_M + k * B₁) ≤ P ^ condBoundRadExp B_N B_M B₁ k :=
    Nat.pow_le_pow_right hP (le_max_right 1 _)
  refine ⟨hCrad_pos, hBrad_pos, ?_⟩
  calc siegelRad (2 * N_pkt)
      ≤ 2 * siegelRad N * siegelRad M * (∏ q ∈ Q, q) := hbase
    _ ≤ condBoundRadConst C_N C_M C₁ k * P ^ (B_N + B_M + k * B₁) := hrearr ▸ hmul_le
    _ ≤ condBoundRadConst C_N C_M C₁ k * P ^ condBoundRadExp B_N B_M B₁ k :=
        Nat.mul_le_mul_left _ hpow_max

/-- Divisibility-power version of `condBound_radical_poly_envelope`: covers any level or
discriminant factor $N_{\mathrm{pkt}} \mid (2 N M \prod_{q \in Q} q)^c$ when $N \le C_N P^{B_N}$
and $M \le C_M P^{B_M}$ ($N, M, P \ge 1$). -/
theorem condBound_radical_poly_envelope_of_pow_dvd
    {N M N_pkt c P C_N B_N C_M B_M C₁ B₁ k : ℕ} {Q : Finset ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hP : 1 ≤ P) (hCN : 1 ≤ C_N) (hCM : 1 ≤ C_M) (hC1 : 1 ≤ C₁)
    (hQcard : Q.card ≤ k) (hQprime : ∀ q ∈ Q, q.Prime) (hQle : ∀ q ∈ Q, q ≤ C₁ * P ^ B₁)
    (hdvd : N_pkt ∣ (2 * N * M * (∏ q ∈ Q, q)) ^ c)
    (hNle : N ≤ C_N * P ^ B_N) (hMle : M ≤ C_M * P ^ B_M) :
    1 ≤ condBoundRadConst C_N C_M C₁ k ∧
      1 ≤ condBoundRadExp B_N B_M B₁ k ∧
      siegelRad (2 * N_pkt) ≤
        condBoundRadConst C_N C_M C₁ k * P ^ condBoundRadExp B_N B_M B₁ k := by
  have hQpos : ∀ q ∈ Q, 1 ≤ q := fun q hq ↦ (hQprime q hq).one_le
  have hQprod_ne : (∏ q ∈ Q, q) ≠ 0 := (Finset.prod_pos fun q hq ↦ (hQprime q hq).pos).ne'
  have h2NM_ne : 2 * N * M ≠ 0 := by positivity
  have hbase_ne : 2 * N * M * (∏ q ∈ Q, q) ≠ 0 := mul_ne_zero h2NM_ne hQprod_ne
  have h2_dvd : 2 ∣ 2 * N * M * (∏ q ∈ Q, q) := ⟨N * M * (∏ q ∈ Q, q), by ring⟩
  have hmul_dvd : 2 * N_pkt ∣ (2 * N * M * (∏ q ∈ Q, q)) ^ (c + 1) := by
    rw [pow_succ']
    exact mul_dvd_mul h2_dvd hdvd
  have hsupp : (2 * N_pkt).primeFactors ⊆ (2 * N * M).primeFactors ∪ Q := by
    have h1 := Nat.primeFactors_mono hmul_dvd (pow_ne_zero (c + 1) hbase_ne)
    rw [Nat.primeFactors_pow _ (by omega), Nat.primeFactors_mul h2NM_ne hQprod_ne,
      siegelRad_primeFactors_prod_primes hQprime] at h1
    exact h1
  exact condBound_radical_poly_envelope hP hCN hCM hC1 hQcard hQpos hQle hsupp
    (le_trans (siegelRad_le_self hN) hNle) (le_trans (siegelRad_le_self hM) hMle)

/-- **Tsushima-Type Dimension Composition & Total Coefficient-Field Degree Polynomial Envelope**:
composing $\sum_i [K_i : \mathbb{Q}] \le C_{\mathrm{dim}} N_{\mathrm{pkt}}^a (2m + 1)^b$ with
polynomial bounds $N_{\mathrm{pkt}} \le C_{\mathrm{lvl}} P^{B_{\mathrm{lvl}}}$ and
$2m + 1 \le C_{\mathrm{wt}} P^{B_{\mathrm{wt}}}$ yields an explicit universal polynomial bound
$\sum_i [K_i : \mathbb{Q}] \le C_{\mathrm{deg}} P^{B_{\mathrm{deg}}}$ with
$C_{\mathrm{deg}}, B_{\mathrm{deg}} \ge 1$, together with `Module.Finite` and rank bound for
`spinorHeckeSubalgebra F`. -/
theorem condBound_tsushima_degree_envelope (F : SpinorPacketFamily)
    {P C_dim C_lvl B_lvl C_wt B_wt a b : ℕ}
    (hP : 1 ≤ P) (hCdim : 1 ≤ C_dim) (hClvl : 1 ≤ C_lvl) (hCwt : 1 ≤ C_wt)
    (htsush : ∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i) ≤
      C_dim * F.pktLevel ^ a * (2 * F.weightParam + 1) ^ b)
    (hlvl : F.pktLevel ≤ C_lvl * P ^ B_lvl)
    (hwt : 2 * F.weightParam + 1 ≤ C_wt * P ^ B_wt) :
    1 ≤ condBoundDegConst C_dim C_lvl C_wt a b ∧
      1 ≤ condBoundDegExp B_lvl B_wt a b ∧
      (∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i)) ≤
        condBoundDegConst C_dim C_lvl C_wt a b * P ^ condBoundDegExp B_lvl B_wt a b ∧
      ((∀ i : Fin F.numPkts, FiniteDimensional ℚ (F.coeffField i)) →
        Module.Finite ℤ (spinorHeckeSubalgebra F) ∧
        Module.finrank ℤ (spinorHeckeSubalgebra F) ≤
          condBoundDegConst C_dim C_lvl C_wt a b * P ^ condBoundDegExp B_lvl B_wt a b) := by
  have hCdeg_pos : 1 ≤ condBoundDegConst C_dim C_lvl C_wt a b := by
    unfold condBoundDegConst
    have h1 : 1 ≤ C_lvl ^ a := Nat.one_le_pow a C_lvl hClvl
    have h2 : 1 ≤ C_wt ^ b := Nat.one_le_pow b C_wt hCwt
    exact Nat.mul_pos (Nat.mul_pos hCdim h1) h2
  have hBdeg_pos : 1 ≤ condBoundDegExp B_lvl B_wt a b := le_max_left 1 _
  have hpow_lvl : F.pktLevel ^ a ≤ C_lvl ^ a * P ^ (a * B_lvl) := by
    calc F.pktLevel ^ a
        ≤ (C_lvl * P ^ B_lvl) ^ a := Nat.pow_le_pow_left hlvl a
      _ = C_lvl ^ a * P ^ (a * B_lvl) := by rw [mul_pow, ← pow_mul, mul_comm B_lvl a]
  have hpow_wt : (2 * F.weightParam + 1) ^ b ≤ C_wt ^ b * P ^ (b * B_wt) := by
    calc (2 * F.weightParam + 1) ^ b
        ≤ (C_wt * P ^ B_wt) ^ b := Nat.pow_le_pow_left hwt b
      _ = C_wt ^ b * P ^ (b * B_wt) := by rw [mul_pow, ← pow_mul, mul_comm B_wt b]
  have hdeg_le : (∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i)) ≤
      condBoundDegConst C_dim C_lvl C_wt a b * P ^ condBoundDegExp B_lvl B_wt a b := by
    have h1 : C_dim * F.pktLevel ^ a * (2 * F.weightParam + 1) ^ b ≤
        C_dim * (C_lvl ^ a * P ^ (a * B_lvl)) * (C_wt ^ b * P ^ (b * B_wt)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C_dim hpow_lvl) hpow_wt
    have h2 : C_dim * (C_lvl ^ a * P ^ (a * B_lvl)) * (C_wt ^ b * P ^ (b * B_wt)) =
        condBoundDegConst C_dim C_lvl C_wt a b * P ^ (a * B_lvl + b * B_wt) := by
      unfold condBoundDegConst
      rw [pow_add]
      ring
    have h3 : P ^ (a * B_lvl + b * B_wt) ≤ P ^ condBoundDegExp B_lvl B_wt a b :=
      Nat.pow_le_pow_right hP (le_max_right 1 _)
    exact le_trans htsush (le_trans (h2 ▸ h1) (Nat.mul_le_mul_left _ h3))
  refine ⟨hCdeg_pos, hBdeg_pos, hdeg_le, fun hfin ↦ ?_⟩
  exact ⟨spinorHeckeSubalgebra_finite F hfin,
    le_trans (spinorHeckeSubalgebra_finrank_le F hfin) hdeg_le⟩

/-- **Master Polynomial Hida Congruence Colength Envelope**: composing
`RadicalNormBound.hidaCongruence_colength_le_radical_norm_bound` with polynomial bounds on
`siegelRad (2 * F.pktLevel)`, `2 * F.weightParam + 1`, `rDvr`, and `∑ i, [K_i : ℚ]` certifies
both strict finiteness `len < ⊤` and an explicit universal polynomial bound
`len ≤ ((C_tot * P ^ B_tot : ℕ) : ℕ∞)` with `C_tot, B_tot ≥ 1`. -/
theorem condBound_hidaCongruence_poly_envelope {𝒪 𝕋 : Type*} [CommRing 𝒪] [CommRing 𝕋]
    [Algebra 𝒪 𝕋] {ℓ rDvr : ℕ} {len : ℕ∞} [Fact ℓ.Prime] (lam : 𝕋 →ₐ[𝒪] 𝒪)
    (F : SpinorPacketFamily)
    {P C_r B_r C_rad B_rad C_wt B_wt C_deg B_deg : ℕ}
    (hN : 1 ≤ F.pktLevel) (hm : 1 ≤ F.weightParam) (hP : 1 ≤ P)
    (hCr : 1 ≤ C_r) (hCrad : 1 ≤ C_rad) (hCwt : 1 ≤ C_wt) (hCdeg : 1 ≤ C_deg)
    (htemp : IsTemperedSpinorFamily F) (hsub : IsSubdirectSpinorHecke ℓ rDvr lam F)
    (hlen : len ≤ 2 * Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam))
    (hr : rDvr ≤ C_r * P ^ B_r)
    (hrad : siegelRad (2 * F.pktLevel) ≤ C_rad * P ^ B_rad)
    (hwt : 2 * F.weightParam + 1 ≤ C_wt * P ^ B_wt)
    (hdeg : (∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i)) ≤ C_deg * P ^ B_deg) :
    let C_tot := 18 * C_r * C_rad * C_wt * C_deg ^ 2
    let B_tot := max 1 (B_r + B_rad + B_wt + 2 * B_deg)
    1 ≤ C_tot ∧ 1 ≤ B_tot ∧ len < ⊤ ∧ len ≤ ((C_tot * P ^ B_tot : ℕ) : ℕ∞) := by
  intro C_tot B_tot
  obtain ⟨hfin, hlen_rad⟩ :=
    hidaCongruence_colength_le_radical_norm_bound lam F hN hm htemp hsub hlen
  have hCtot_pos : 1 ≤ C_tot := by
    dsimp only [C_tot]
    have hsq : 1 ≤ C_deg ^ 2 := Nat.one_le_pow 2 C_deg hCdeg
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hCr) hCrad) hCwt) hsq
  have hBtot_pos : 1 ≤ B_tot := le_max_left 1 _
  have hdeg_sq : (∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i)) ^ 2 ≤
      C_deg ^ 2 * P ^ (2 * B_deg) := by
    calc (∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i)) ^ 2
        ≤ (C_deg * P ^ B_deg) ^ 2 := Nat.pow_le_pow_left hdeg 2
      _ = C_deg ^ 2 * P ^ (2 * B_deg) := by rw [mul_pow, ← pow_mul, mul_comm B_deg 2]
  have hnat_le :
      18 * rDvr * natSquarefreeRadical (2 * F.pktLevel) * (2 * F.weightParam + 1) *
        (∑ i : Fin F.numPkts, Module.finrank ℚ (F.coeffField i)) ^ 2 ≤ C_tot * P ^ B_tot := by
    rw [← siegelRad_eq_natSquarefreeRadical]
    have h1 : 18 * rDvr ≤ 18 * (C_r * P ^ B_r) := Nat.mul_le_mul_left 18 hr
    have h2 : 18 * rDvr * siegelRad (2 * F.pktLevel) ≤
        18 * (C_r * P ^ B_r) * (C_rad * P ^ B_rad) := Nat.mul_le_mul h1 hrad
    have h3 : 18 * rDvr * siegelRad (2 * F.pktLevel) * (2 * F.weightParam + 1) ≤
        18 * (C_r * P ^ B_r) * (C_rad * P ^ B_rad) * (C_wt * P ^ B_wt) :=
      Nat.mul_le_mul h2 hwt
    have h4 := Nat.mul_le_mul h3 hdeg_sq
    have hrearr :
        18 * (C_r * P ^ B_r) * (C_rad * P ^ B_rad) * (C_wt * P ^ B_wt) *
            (C_deg ^ 2 * P ^ (2 * B_deg)) =
          C_tot * P ^ (B_r + B_rad + B_wt + 2 * B_deg) := by
      dsimp only [C_tot]
      rw [pow_add, pow_add, pow_add]
      ring
    have h5 : P ^ (B_r + B_rad + B_wt + 2 * B_deg) ≤ P ^ B_tot :=
      Nat.pow_le_pow_right hP (le_max_right 1 _)
    exact le_trans (hrearr ▸ h4) (Nat.mul_le_mul_left C_tot h5)
  exact ⟨hCtot_pos, hBtot_pos, hfin, le_trans hlen_rad (ENat.natCast_le_natCast.mpr hnat_le)⟩

/-- **Explicit Domination of Standard Klingen and Yoshida Level Conductors**:
for every $N, M \ge 1$ and arbitrary exponents $r \in \mathbb{N}$, $a, b \ge 1$:
1. for $N_{\mathrm{pkt}} = N M$: $\mathrm{rad}(2 N M) \mid 2\,\mathrm{rad}(N)\,\mathrm{rad}(M)$,
   $\mathrm{rad}(2 N M) \le 2\,\mathrm{rad}(N)\,\mathrm{rad}(M) \le 2 N M$, and
   $2 N M \le 2 \max(N, M)^2$;
2. for $N_{\mathrm{pkt}} = 4 N^2 M$: exact collapse
   $\mathrm{rad}(2 \cdot 4 N^2 M) = \mathrm{rad}(2 N M) \le 2\,\mathrm{rad}(N)\,\mathrm{rad}(M)$,
   and $2 \cdot 4 N^2 M \le 8 \max(N, M)^3$;
3. for general prime-power level $N_{\mathrm{pkt}} = 2^r N^a M^b$:
   $\mathrm{rad}(2 \cdot 2^r N^a M^b) = \mathrm{rad}(2 N M) \le
   2\,\mathrm{rad}(N)\,\mathrm{rad}(M)$. -/
theorem condBound_klingen_yoshida_conductors {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (siegelRad (2 * (N * M)) ∣ 2 * siegelRad N * siegelRad M ∧
      siegelRad (2 * (N * M)) ≤ 2 * siegelRad N * siegelRad M ∧
      2 * (N * M) ≤ 2 * (max N M) ^ 2) ∧
    (siegelRad (2 * (4 * N ^ 2 * M)) = siegelRad (2 * N * M) ∧
      siegelRad (2 * (4 * N ^ 2 * M)) ≤ 2 * siegelRad N * siegelRad M ∧
      2 * (4 * N ^ 2 * M) ≤ 8 * (max N M) ^ 3) ∧
    ∀ r a b : ℕ, 1 ≤ a → 1 ≤ b →
      siegelRad (2 * (2 ^ r * N ^ a * M ^ b)) = siegelRad (2 * N * M) ∧
      siegelRad (2 * (2 ^ r * N ^ a * M ^ b)) ≤ 2 * siegelRad N * siegelRad M := by
  have hNM_dvd := siegelRad_two_mul_of_dvd_pow (N := N) (M := M) (N_pkt := N * M) (c := 1) hN hM
    ⟨2, by ring⟩
  have hN_le : N ≤ max N M := le_max_left N M
  have hM_le : M ≤ max N M := le_max_right N M
  have h2NM_le : 2 * (N * M) ≤ 2 * (max N M) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hN_le hM_le)
  have hgen : ∀ r a b : ℕ, 1 ≤ a → 1 ≤ b →
      siegelRad (2 * (2 ^ r * N ^ a * M ^ b)) = siegelRad (2 * N * M) := fun r a b ha hb ↦ by
    have h2r : 2 * (2 ^ r * N ^ a * M ^ b) = 2 ^ (r + 1) * N ^ a * M ^ b := by
      rw [pow_succ']; ring
    rw [h2r, siegelRad, siegelRad]
    congr 1
    have h2ne : 2 ^ (r + 1) ≠ 0 := pow_ne_zero _ (by decide)
    have hNne : N ^ a ≠ 0 := pow_ne_zero _ (by omega)
    have hMne : M ^ b ≠ 0 := pow_ne_zero _ (by omega)
    rw [Nat.primeFactors_mul (mul_ne_zero h2ne hNne) hMne,
      Nat.primeFactors_mul h2ne hNne,
      Nat.primeFactors_pow 2 (by omega), Nat.primeFactors_pow N (by omega),
      Nat.primeFactors_pow M (by omega),
      Nat.primeFactors_mul (mul_ne_zero (by decide) (by omega)) (by omega),
      Nat.primeFactors_mul (by decide) (by omega)]
  have h4N2M_eq : siegelRad (2 * (4 * N ^ 2 * M)) = siegelRad (2 * N * M) := by
    have heq : 2 * (4 * N ^ 2 * M) = 2 * (2 ^ 2 * N ^ 2 * M ^ 1) := by ring
    rw [heq]
    exact hgen 2 2 1 (by decide) (by decide)
  have h4N2M_le : 2 * (4 * N ^ 2 * M) ≤ 8 * (max N M) ^ 3 := by
    have h1 : N ^ 2 * M ≤ (max N M) ^ 2 * max N M :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hN_le 2) hM_le
    rw [show (max N M) ^ 2 * max N M = (max N M) ^ 3 by ring] at h1
    linarith
  have hbase_le : siegelRad (2 * N * M) ≤ 2 * siegelRad N * siegelRad M := by
    simpa only [mul_assoc] using hNM_dvd.2
  refine ⟨⟨hNM_dvd.1, hNM_dvd.2, h2NM_le⟩,
    ⟨h4N2M_eq, h4N2M_eq ▸ hbase_le, h4N2M_le⟩,
    fun r a b ha hb ↦ ⟨hgen r a b ha hb, (hgen r a b ha hb) ▸ hbase_le⟩⟩

end PolynomialEnvelopes

/-! ### 3. Ground Realizations ($N = 12, M = 5, m = 2$) and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Exact squarefree radical of `primorial x = ∏_{p ≤ x, p prime} p`: `siegelRad (x#) = x#`. -/
theorem siegelRad_primorial (x : ℕ) : siegelRad (primorial x) = primorial x := by
  have hprimes : ∀ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p.Prime := fun _ hp ↦
    (Finset.mem_filter.mp hp).2
  rw [siegelRad, primorial, siegelRad_primeFactors_prod_primes hprimes]

private theorem condBound_sum_range_double (t : ℕ) :
    2 * (∑ j ∈ Finset.range t, j) = t * (t - 1) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem condBound_pow_le_primorial_two_pow (t : ℕ) :
    2 ^ (∑ j ∈ Finset.range t, j) ≤ primorial (2 ^ t) := by
  induction t with
  | zero =>
    simpa only [Finset.sum_range_zero, pow_zero] using
      Nat.one_le_iff_ne_zero.mpr (primorial_pos 1).ne'
  | succ k ih =>
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (pow_ne_zero k (by decide))
    have hq_le_pow : q ≤ 2 ^ (k + 1) := by rw [pow_succ']; exact hq_le
    let s₁ := (Finset.range (2 ^ k + 1)).filter Nat.Prime
    let s₂ := (Finset.range (2 ^ (k + 1) + 1)).filter Nat.Prime
    have hq_not_mem : q ∉ s₁ := by
      simp only [s₁, Finset.mem_filter, Finset.mem_range]
      omega
    have hsub : insert q s₁ ⊆ s₂ := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp₁
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_prime⟩
      · rcases Finset.mem_filter.mp hp₁ with ⟨hr, hpp⟩
        have hr' : p < 2 ^ k + 1 := Finset.mem_range.mp hr
        have hp_le : p ≤ 2 ^ (k + 1) :=
          le_trans (Nat.lt_succ_iff.mp hr') (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le), hpp⟩
    have hprod_le : q * primorial (2 ^ k) ≤ primorial (2 ^ (k + 1)) := by
      have hdvd : (∏ p ∈ insert q s₁, p) ∣ ∏ p ∈ s₂, p :=
        Finset.prod_dvd_prod_of_subset _ _ id hsub
      rw [Finset.prod_insert hq_not_mem] at hdvd
      exact Nat.le_of_dvd (primorial_pos (2 ^ (k + 1))) hdvd
    calc 2 ^ (∑ j ∈ Finset.range (k + 1), j)
        = 2 ^ k * 2 ^ (∑ j ∈ Finset.range k, j) := by
            rw [Finset.sum_range_succ, pow_add, mul_comm]
      _ ≤ q * primorial (2 ^ k) := Nat.mul_le_mul (le_of_lt hq_gt) ih
      _ ≤ primorial (2 ^ (k + 1)) := hprod_le

/-- **Concrete Ground Realization at $N = 12, M = 5, m = 2$**:
1. $\mathrm{rad}(12) = 6$, $\mathrm{rad}(5) = 5$, $\mathrm{rad}(2 \cdot (12 \cdot 5)) = 30$, and
   exact prime-power collapse $\mathrm{rad}(2 \cdot (4 \cdot 12^2 \cdot 5)) = \mathrm{rad}(5760)
   = 30$, dividing and bounded by $2 \cdot \mathrm{rad}(12) \cdot \mathrm{rad}(5) = 60$;
2. Explicit unramified Bertrand test prime $q = 7$ satisfying $5 \le 7 \le 4 \cdot 30$ and
   $7 \nmid 2 \cdot 5760$;
3. Concrete Tsushima envelope evaluation at $m = 2$ ($2m + 1 = 5$). -/
theorem condBound_ground_realization_N12_M5_m2 :
    siegelRad 12 = 6 ∧
      siegelRad 5 = 5 ∧
      siegelRad (2 * (12 * 5)) = 30 ∧
      siegelRad (2 * (4 * 12 ^ 2 * 5)) = 30 ∧
      siegelRad (2 * (4 * 12 ^ 2 * 5)) ∣ 2 * siegelRad 12 * siegelRad 5 ∧
      siegelRad (2 * (4 * 12 ^ 2 * 5)) ≤ 2 * siegelRad 12 * siegelRad 5 ∧
      (Nat.Prime 7 ∧ 5 ≤ 7 ∧ 7 ≤ 4 * siegelRad (2 * (4 * 12 ^ 2 * 5)) ∧
        ¬ (7 ∣ 2 * (4 * 12 ^ 2 * 5))) ∧
      (2 * 2 + 1 = 5 ∧
        condBoundRadConst 1 1 1 0 = 2 ∧
        condBoundRadExp 1 1 1 0 = 2) := by
  have h12 : siegelRad 12 = 6 := by
    have hfac : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [hfac, siegelRad_mul_eq_of_coprime (by norm_num),
      siegelRad_prime_pow Nat.prime_two (by decide), siegelRad_prime (by norm_num)]
  have h5 : siegelRad 5 = 5 := siegelRad_prime (by norm_num)
  have h120 : siegelRad (2 * (12 * 5)) = 30 := by
    have hfac : 2 * (12 * 5) = 2 ^ 3 * 3 * 5 := by norm_num
    rw [hfac, siegelRad_mul_eq_of_coprime (by norm_num),
      siegelRad_mul_eq_of_coprime (by norm_num),
      siegelRad_prime_pow Nat.prime_two (by decide),
      siegelRad_prime (by norm_num), h5]
  have hky := condBound_klingen_yoshida_conductors (N := 12) (M := 5) (by decide) (by decide)
  have h5760 : siegelRad (2 * (4 * 12 ^ 2 * 5)) = 30 := by
    rw [hky.2.1.1, show 2 * 12 * 5 = 2 * (12 * 5) by norm_num, h120]
  refine ⟨h12, h5, h120, h5760,
    by rw [h5760, h12, h5]; decide,
    by rw [h5760, h12, h5]; decide,
    ⟨by norm_num, by decide, by rw [h5760]; decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩⟩

/-- **Sharpness of Prime-Power Invariance vs. Unbounded Primorial Growth**:
1. For every base $N \ge 2$, the prime-power tower $N^k$ ($k \ge 1$) grows unboundedly while its
   squarefree radical remains strictly constant: $\mathrm{rad}(N^k) = \mathrm{rad}(N)$ (and
   concretely $\mathrm{rad}(12^k) = 6$ for every $k \ge 1$);
2. Conversely, the squarefree primorial $\mathrm{primorial}(x) = \prod_{p \le x} p$ equals its own
   squarefree radical and exceeds every polynomial bound $C \cdot x^B$ for all $C, B \in
   \mathbb{N}$. -/
theorem condBound_sharpness_pow_and_primorial :
    (∀ N : ℕ, 2 ≤ N → (∀ k : ℕ, 1 ≤ k → siegelRad (N ^ k) = siegelRad N) ∧
        ∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < N ^ k) ∧
      (∀ k : ℕ, 1 ≤ k → siegelRad (12 ^ k) = 6) ∧
      (∀ C B : ℕ, ∃ x : ℕ, 1 ≤ x ∧ C * x ^ B < siegelRad (primorial x)) := by
  have hpow : ∀ N : ℕ, 2 ≤ N → (∀ k : ℕ, 1 ≤ k → siegelRad (N ^ k) = siegelRad N) ∧
      ∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < N ^ k := fun N hN ↦
    ⟨fun _ hk ↦ siegelRad_pow hk, fun B ↦ ⟨B + 1, by omega, by
      have h2 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (B + 1) ≤ N ^ (B + 1) := Nat.pow_le_pow_left hN (B + 1)
      omega⟩⟩
  have h12 : ∀ k : ℕ, 1 ≤ k → siegelRad (12 ^ k) = 6 := fun _ hk ↦
    (siegelRad_pow hk).trans condBound_ground_realization_N12_M5_m2.1
  have hprim : ∀ C B : ℕ, ∃ x : ℕ, 1 ≤ x ∧ C * x ^ B < siegelRad (primorial x) := by
    intro C B
    let t : ℕ := 2 * C + 2 * B + 4
    refine ⟨2 ^ t, Nat.one_le_pow t 2 (by decide), ?_⟩
    rw [siegelRad_primorial]
    have hsum_ge : C + t * B ≤ ∑ j ∈ Finset.range t, j := by
      have h2sum := condBound_sum_range_double t
      have ht4 : 4 ≤ t := by dsimp only [t]; omega
      have hmul : 2 * (C + t * B) ≤ t * (t - 1) := by
        have hsub : t - 1 = 2 * C + 2 * B + 3 := by dsimp only [t]; omega
        rw [hsub]
        dsimp only [t]
        nlinarith
      omega
    have hC_lt : C < 2 ^ C := Nat.lt_two_pow_self
    have hpos : 0 < (2 ^ t) ^ B := Nat.one_le_pow B (2 ^ t) (Nat.one_le_pow t 2 (by decide))
    calc C * (2 ^ t) ^ B
        < 2 ^ C * (2 ^ t) ^ B := Nat.mul_lt_mul_of_pos_right hC_lt hpos
      _ = 2 ^ (C + t * B) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (∑ j ∈ Finset.range t, j) := Nat.pow_le_pow_right (by decide) hsum_ge
      _ ≤ primorial (2 ^ t) := condBound_pow_le_primorial_two_pow t
  exact ⟨hpow, h12, hprim⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
