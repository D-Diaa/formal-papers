module

public import PaperLib.Combinatorics.Enumerative.QFibonomial.Basic
import PaperLib.RingTheory.HabiroRing.Cyclotomic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Universal $q$-FiboCatalan Polynomials and Fibonacci Rank of Apparition

This module establishes the Fibonacci rank of apparition, the cyclotomic divisibility theorem
$[F_{m + n}]_X \mid \binom{m + n}{n}_X^F$ of Bergeron, Ceballos, and Küstner (2020) when
$\gcd(m, n) \in \{1, 2\}$, and the resulting universal $q$-FiboCatalan polynomials
$\mathcal{C}_{m, n}(X) \in R[X]$ and FiboCatalan numbers $\mathcal{C}_{m, n} \in \mathbb{N}$:
\[
  [F_{m + n}]_X \, \mathcal{C}_{m, n}(X) = \binom{m + n}{n}_X^F,
  \qquad
  \mathcal{C}_{m, n} = \frac{1}{F_{m + n}} \binom{m + n}{n}^F.
\]

## Main declarations

- `PaperLib.QFibonomial.exists_pos_dvd_fib`, `PaperLib.QFibonomial.fibRankApparition`:
  Fibonacci rank of apparition $z(d) = \min \{r \ge 1 : d \mid F_r\}$ for $d \ge 1$ (and $0$ at
  $d = 0$), with characterization $d \mid F_i \iff z(d) \mid i$, lower bound $3 \le z(d)$ for
  $d \ge 2$, and divisor count $|\{i \in [1, k] : d \mid F_i\}| = \lfloor k / z(d) \rfloor$.
- `PaperLib.QFibonomial.add_div_eq_div_add_div_add_one`,
  `PaperLib.QFibonomial.add_sub_one_div_eq_div_add_div`:
  exact floor identities for $r \ge 3$ dividing $m + n$ with $\gcd(m, n) \in \{1, 2\}$.
- `PaperLib.QFibonomial.emultiplicity_cyclotomic_polyQInt`,
  `PaperLib.QFibonomial.emultiplicity_cyclotomic_polyQInt_fib`,
  `PaperLib.QFibonomial.emultiplicity_cyclotomic_polyQFibFactorial`,
  `PaperLib.QFibonomial.cyclotomic_dvd_polyQFibonomial`,
  `PaperLib.QFibonomial.polyQInt_fib_add_dvd_polyQFibonomial_rat`,
  `PaperLib.QFibonomial.polyQInt_fib_add_dvd_polyQFibonomial`: cyclotomic multiplicity
  computations in $\mathbb{Q}[X]$ and the universal divisibility
  $[F_{m + n}]_X \mid \binom{m + n}{n}_X^F$ in $R[X]$ over any ring $R$ whenever
  $\gcd(m, n) \in \{1, 2\}$.
- `PaperLib.QFibonomial.fiboCatalan`, `PaperLib.QFibonomial.polyQFiboCatalan`: FiboCatalan
  numbers and universal $q$-FiboCatalan polynomials in $R[X]$, with factorial clearing,
  monicity, exact degree $F_{m + n + 1} + 2 - F_{m + 2} - F_{n + 2}$, palindromicity,
  symmetry, evaluation at $X = 1$, positive witness $\mathcal{C}_{2, 3}(X) = 1 + X + X^2$,
  and the sharpness counterexample $[F_6]_X \nmid \binom{6}{3}_X^F$ in $\mathbb{Z}[X]$ showing
  $\gcd(3, 3) = 3$ fails divisibility.

## References

- N. Bergeron, C. Ceballos, and J. Küstner, *Elliptic and $q$-analogs of the Fibonomial numbers*,
  SIGMA 16 (2020), 076.
-/

public section

namespace PaperLib.QFibonomial

open _root_.QAnalogue

section FibRankApparition

private lemma fib_pair_mod_step {d r t : ℕ}
    (h1 : (Nat.fib (t + 1) : ℤ) ≡ Nat.fib (t + 1 + r) [ZMOD d])
    (h2 : (Nat.fib (t + 2) : ℤ) ≡ Nat.fib (t + 2 + r) [ZMOD d]) :
    (Nat.fib t : ℤ) ≡ Nat.fib (t + r) [ZMOD d] := by
  have ht : (Nat.fib t : ℤ) = (Nat.fib (t + 2) : ℤ) - (Nat.fib (t + 1) : ℤ) := by
    have h := Nat.fib_add_two (n := t)
    omega
  have htr : (Nat.fib (t + r) : ℤ) =
      (Nat.fib (t + 2 + r) : ℤ) - (Nat.fib (t + 1 + r) : ℤ) := by
    have h := Nat.fib_add_two (n := t + r)
    rw [show t + r + 2 = t + 2 + r by omega, show t + r + 1 = t + 1 + r by omega] at h
    omega
  rw [ht, htr]
  exact h2.sub h1

private lemma fib_zero_mod_of_pair {d r : ℕ} :
    ∀ a : ℕ,
      (Nat.fib a : ℤ) ≡ Nat.fib (a + r) [ZMOD d] →
      (Nat.fib (a + 1) : ℤ) ≡ Nat.fib (a + 1 + r) [ZMOD d] →
      (Nat.fib 0 : ℤ) ≡ Nat.fib r [ZMOD d]
  | 0, h0, _ => by simpa using h0
  | a + 1, ha, ha1 => fib_zero_mod_of_pair a (fib_pair_mod_step ha ha1) ha

/-- For every positive integer `d`, there exists a positive index $r \ge 1$ such that
$d \mid F_r$. -/
theorem exists_pos_dvd_fib (d : ℕ) (hd : 0 < d) : ∃ r : ℕ, 0 < r ∧ d ∣ Nat.fib r := by
  let f : Fin (d * d + 1) → Fin d × Fin d :=
    fun k ↦ (⟨Nat.fib k % d, Nat.mod_lt _ hd⟩, ⟨Nat.fib (k + 1) % d, Nat.mod_lt _ hd⟩)
  have hcard : Fintype.card (Fin d × Fin d) < Fintype.card (Fin (d * d + 1)) := by
    simp [Fintype.card_prod]
  obtain ⟨j, k, hjk, hfk⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair :
      ∀ {a b : ℕ}, a < b → Nat.fib a % d = Nat.fib b % d →
        Nat.fib (a + 1) % d = Nat.fib (b + 1) % d →
        ∃ r : ℕ, 0 < r ∧ d ∣ Nat.fib r := by
    intro a b hab h0 h1
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    have ha : (Nat.fib a : ℤ) ≡ Nat.fib (a + (b - a)) [ZMOD d] := by
      rw [Int.ModEq, Nat.add_sub_cancel' hab.le]
      exact_mod_cast h0
    have ha1 : (Nat.fib (a + 1) : ℤ) ≡ Nat.fib (a + 1 + (b - a)) [ZMOD d] := by
      rw [Int.ModEq, show a + 1 + (b - a) = b + 1 by omega]
      exact_mod_cast h1
    have hzero := (fib_zero_mod_of_pair a ha ha1).symm
    rw [Nat.fib_zero, Nat.cast_zero, Int.modEq_zero_iff_dvd] at hzero
    exact Int.natCast_dvd_natCast.mp hzero
  have hfst : Nat.fib j % d = Nat.fib k % d := congrArg (fun p ↦ (p.1 : ℕ)) hfk
  have hsnd : Nat.fib (j + 1) % d = Nat.fib (k + 1) % d := congrArg (fun p ↦ (p.2 : ℕ)) hfk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
  · exact hpair hlt hfst hsnd
  · exact hpair hlt hfst.symm hsnd.symm

/-- The Fibonacci rank of apparition $z(d)$, defined as the least $r \ge 1$ such that $d \mid F_r$
for $d > 0$, and $0$ for $d = 0$. -/
def fibRankApparition (d : ℕ) : ℕ :=
  if hd : 0 < d then Nat.find (exists_pos_dvd_fib d hd) else 0

/-- Explicit unfolding of `PaperLib.QFibonomial.fibRankApparition`. -/
lemma fibRankApparition_def (d : ℕ) :
    fibRankApparition d = if hd : 0 < d then Nat.find (exists_pos_dvd_fib d hd) else 0 := by rfl

/-- Boundary value $z(0) = 0$. -/
@[simp, grind =] lemma fibRankApparition_zero : fibRankApparition 0 = 0 := by
  simp [fibRankApparition_def]

/-- For $0 < d$, the Fibonacci rank of apparition $z(d)$ is strictly positive. -/
theorem fibRankApparition_pos {d : ℕ} (hd : 0 < d) : 0 < fibRankApparition d := by
  rw [fibRankApparition_def, dite_eq_left hd]
  exact (Nat.find_spec (exists_pos_dvd_fib d hd)).1

/-- For every $d \in \mathbb{N}$, $d \mid F_{z(d)}$. -/
theorem dvd_fib_fibRankApparition (d : ℕ) : d ∣ Nat.fib (fibRankApparition d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [fibRankApparition_def, dite_eq_left hd]
    exact (Nat.find_spec (exists_pos_dvd_fib d hd)).2

/-- Minimality of $z(d)$: if $0 < r$ and $d \mid F_r$, then $z(d) \le r$. -/
theorem fibRankApparition_le {d r : ℕ} (hr : 0 < r) (hd : d ∣ Nat.fib r) :
    fibRankApparition d ≤ r := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp
  · rw [fibRankApparition_def, dite_eq_left hdpos]
    exact Nat.find_min' (exists_pos_dvd_fib d hdpos) ⟨hr, hd⟩

/-- Exact value $z(1) = 1$. -/
@[simp, grind =] lemma fibRankApparition_one : fibRankApparition 1 = 1 := by
  refine le_antisymm ?_ (fibRankApparition_pos Nat.one_pos)
  exact fibRankApparition_le Nat.one_pos (one_dvd _)

/-- Rank-of-apparition divisibility equivalence: for $0 < d$ and $i \in \mathbb{N}$,
$d \mid F_i \iff z(d) \mid i$. -/
theorem fibRankApparition_dvd_iff {d : ℕ} (hd : 0 < d) (i : ℕ) :
    d ∣ Nat.fib i ↔ fibRankApparition d ∣ i := by
  constructor
  · intro hi
    rcases Nat.eq_zero_or_pos i with rfl | _
    · exact dvd_zero _
    · set r := fibRankApparition d
      have hr : 0 < r := fibRankApparition_pos hd
      have hgpos : 0 < Nat.gcd r i := Nat.gcd_pos_of_pos_left i hr
      have hd_gcd : d ∣ Nat.fib (Nat.gcd r i) := by
        rw [Nat.fib_gcd]
        exact Nat.dvd_gcd (dvd_fib_fibRankApparition d) hi
      have hle : r ≤ Nat.gcd r i := fibRankApparition_le hgpos hd_gcd
      have hge : Nat.gcd r i ≤ r := Nat.le_of_dvd hr (Nat.gcd_dvd_left r i)
      have heq : Nat.gcd r i = r := le_antisymm hge hle
      rw [← heq]
      exact Nat.gcd_dvd_right r i
  · intro hri
    exact dvd_trans (dvd_fib_fibRankApparition d) (Nat.fib_dvd _ _ hri)

/-- Lower bound $3 \le z(d)$ for every $d \ge 2$. -/
theorem three_le_fibRankApparition {d : ℕ} (hd : 2 ≤ d) : 3 ≤ fibRankApparition d := by
  have hdpos : 0 < d := by omega
  have hrpos : 0 < fibRankApparition d := fibRankApparition_pos hdpos
  have hdvd := dvd_fib_fibRankApparition d
  by_contra hlt
  have hcases : fibRankApparition d = 1 ∨ fibRankApparition d = 2 := by omega
  rcases hcases with h | h
  · rw [h, Nat.fib_one] at hdvd
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
  · rw [h, Nat.fib_two] at hdvd
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)

/-- For $0 < d$ and $k \in \mathbb{N}$, the number of indices $i \in [1, k]$ with $d \mid F_i$
equals $\lfloor k / z(d) \rfloor$. -/
theorem card_Icc_dvd_fib {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (Finset.filter (fun i ↦ d ∣ Nat.fib i) (Finset.Icc 1 k)).card =
      k / fibRankApparition d := by
  set r := fibRankApparition d
  have hr : 0 < r := fibRankApparition_pos hd
  have hcard : (Finset.Icc 1 (k / r)).card = k / r := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  refine (Finset.card_bij (fun j _ ↦ r * j) ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, (Nat.mul_le_mul_left r hj.2).trans (Nat.mul_div_le k r)⟩, ?_⟩
    exact (fibRankApparition_dvd_iff hd (r * j)).mpr (dvd_mul_right r j)
  · intro j₁ _ j₂ _ heq
    exact Nat.mul_left_cancel hr heq
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨j, hj⟩ := (fibRankApparition_dvd_iff hd i).mp hi.2
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hj.symm⟩
    · by_contra hj0
      have hjz : j = 0 := by omega
      rw [hjz, mul_zero] at hj
      omega
    · exact (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm, ← hj]; exact hi.1.2)

end FibRankApparition

section FloorAndCyclotomicMultiplicity
open scoped _root_.Polynomial

private lemma remainder_sum_eq_divisor {m n r : ℕ} (hr3 : 3 ≤ r) (hr : r ∣ m + n)
    (hg : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    m % r + n % r = r := by
  have hrpos : 0 < r := by omega
  have hmod_m := Nat.div_add_mod m r
  have hmod_n := Nat.div_add_mod n r
  have hm_lt : m % r < r := Nat.mod_lt m hrpos
  have hn_lt : n % r < r := Nat.mod_lt n hrpos
  have hsum : m + n = r * (m / r + n / r) + (m % r + n % r) := by
    rw [mul_add]
    omega
  have hrdvd : r ∣ m % r + n % r := (Nat.dvd_add_right (dvd_mul_right r (m / r + n / r))).mp
    (hsum ▸ hr)
  obtain ⟨k, hk⟩ := hrdvd
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz, mul_zero] at hk
    have hrm : r ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have hrn : r ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have hrg : r ∣ Nat.gcd m n := Nat.dvd_gcd hrm hrn
    rcases hg with h1 | h2
    · rw [h1] at hrg
      exact absurd (Nat.le_of_dvd Nat.one_pos hrg) (by omega)
    · rw [h2] at hrg
      exact absurd (Nat.le_of_dvd (by decide) hrg) (by omega)
  have hk_lt : k < 2 := by
    by_contra hk2
    have hle : r * 2 ≤ r * k := Nat.mul_le_mul_left r (by omega)
    rw [mul_comm r 2] at hle
    omega
  have hk1 : k = 1 := by omega
  rw [hk, hk1, mul_one]

/-- Floor addition identity: if $r \ge 3$, $r \mid m + n$, and $\gcd(m, n) \in \{1, 2\}$, then
$\lfloor (m + n) / r \rfloor = \lfloor m / r \rfloor + \lfloor n / r \rfloor + 1$. -/
theorem add_div_eq_div_add_div_add_one {m n r : ℕ} (hr3 : 3 ≤ r) (hr : r ∣ m + n)
    (hg : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    (m + n) / r = m / r + n / r + 1 := by
  have hrpos : 0 < r := by omega
  have hrem := remainder_sum_eq_divisor hr3 hr hg
  have hmod_m := Nat.div_add_mod m r
  have hmod_n := Nat.div_add_mod n r
  have hmn : m + n = r * (m / r + n / r + 1) := by nlinarith
  rw [hmn, Nat.mul_div_right _ hrpos]

/-- Predecessor floor identity: if $r \ge 3$, $r \mid m + n$, and $\gcd(m, n) \in \{1, 2\}$, then
$\lfloor (m + n - 1) / r \rfloor = \lfloor m / r \rfloor + \lfloor n / r \rfloor$. -/
theorem add_sub_one_div_eq_div_add_div {m n r : ℕ} (hr3 : 3 ≤ r) (hr : r ∣ m + n)
    (hg : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    (m + n - 1) / r = m / r + n / r := by
  have hrpos : 0 < r := by omega
  have hrem := remainder_sum_eq_divisor hr3 hr hg
  have hmod_m := Nat.div_add_mod m r
  have hmod_n := Nat.div_add_mod n r
  have hmn1 : m + n - 1 = (r - 1) + r * (m / r + n / r) := by
    rw [mul_add]
    omega
  rw [hmn1, Nat.add_mul_div_left _ _ hrpos, Nat.div_eq_of_lt (by omega), zero_add]

private lemma prime_cyclotomic_rat {d : ℕ} (hd : 0 < d) :
    Prime (Polynomial.cyclotomic d ℚ) :=
  irreducible_iff_prime.mp (Polynomial.cyclotomic.irreducible_rat hd)

/-- For $d \ge 2$ and $m \ge 1$, the cyclotomic polynomial $\Phi_d(X) \in \mathbb{Q}[X]$ has
exact `emultiplicity` $1$ in $[m]_X$ if $d \mid m$ and $0$ otherwise. -/
theorem emultiplicity_cyclotomic_polyQInt {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) :
    emultiplicity (Polynomial.cyclotomic d ℚ) (polyQInt ℚ m) = if d ∣ m then 1 else 0 := by
  classical
  have hdpos : 0 < d := by omega
  have hp : Prime (Polynomial.cyclotomic d ℚ) := prime_cyclotomic_rat hdpos
  rw [polyQInt_eq_prod_cyclotomic ℚ hm, Finset.emultiplicity_prod hp]
  have hterm : ∀ e ∈ m.divisors.erase 1,
      emultiplicity (Polynomial.cyclotomic d ℚ) (Polynomial.cyclotomic e ℚ) =
        if e = d then (1 : ℕ∞) else 0 := by
    intro e _
    split_ifs with he
    · subst he
      simpa using emultiplicity_pow_self_of_prime hp 1
    · rw [emultiplicity_eq_zero]
      have hcop := Polynomial.cyclotomic.isCoprime_rat (Ne.symm he)
      rwa [Irreducible.coprime_iff_not_dvd (Polynomial.cyclotomic.irreducible_rat hdpos)] at hcop
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem : d ∈ m.divisors.erase 1 ↔ d ∣ m := by
    simp [Finset.mem_erase, Nat.mem_divisors, hm.ne', show d ≠ 1 by omega]
  exact if_congr hmem rfl rfl

/-- For $d \ge 2$ and $i \ge 1$, the cyclotomic polynomial $\Phi_d(X) \in \mathbb{Q}[X]$ has
exact `emultiplicity` $1$ in $[F_i]_X$ if $d \mid F_i$ and $0$ otherwise. -/
theorem emultiplicity_cyclotomic_polyQInt_fib {d i : ℕ} (hd : 2 ≤ d) (hi : 1 ≤ i) :
    emultiplicity (Polynomial.cyclotomic d ℚ) (polyQInt ℚ (Nat.fib i)) =
      if d ∣ Nat.fib i then 1 else 0 :=
  emultiplicity_cyclotomic_polyQInt hd (Nat.fib_pos.mpr hi)

/-- For every $d \ge 2$ and $k \in \mathbb{N}$, the cyclotomic polynomial
$\Phi_d(X) \in \mathbb{Q}[X]$ divides the Fibonacci $q$-factorial $[F_k]_X^!$ with exact
`emultiplicity` $\lfloor k / z(d) \rfloor$. -/
theorem emultiplicity_cyclotomic_polyQFibFactorial {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    emultiplicity (Polynomial.cyclotomic d ℚ) (polyQFibFactorial ℚ k) =
      (k / fibRankApparition d : ℕ) := by
  have hdpos : 0 < d := by omega
  have hp : Prime (Polynomial.cyclotomic d ℚ) := prime_cyclotomic_rat hdpos
  have hprod : polyQFibFactorial ℚ k = ∏ i ∈ Finset.Icc 1 k, polyQInt ℚ (Nat.fib i) := by
    simpa [polyQFibFactorial_def, polyQInt_def] using
      qFibFactorial_eq_prod_Icc (Polynomial.X : ℚ[X]) k
  rw [hprod, Finset.emultiplicity_prod hp]
  have hsum :
      ∑ i ∈ Finset.Icc 1 k, emultiplicity (Polynomial.cyclotomic d ℚ) (polyQInt ℚ (Nat.fib i)) =
        ∑ i ∈ Finset.Icc 1 k, if d ∣ Nat.fib i then (1 : ℕ∞) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact emultiplicity_cyclotomic_polyQInt_fib hd (Finset.mem_Icc.mp hi).1
  rw [hsum, Finset.sum_boole, ← card_Icc_dvd_fib hdpos k]

private lemma add_pos_of_gcd_one_or_two {m n : ℕ} (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    0 < m + n := by
  by_contra h0
  have hm0 : m = 0 := by omega
  have hn0 : n = 0 := by omega
  rw [hm0, hn0, Nat.gcd_zero_left] at h
  omega

/-- Whenever $\gcd(m, n) \in \{1, 2\}$, every cyclotomic factor $\Phi_d(X) \in \mathbb{Q}[X]$ of
$[F_{m + n}]_X$ divides the $q$-Fibonomial polynomial $\binom{m + n}{n}_X^F$ in $\mathbb{Q}[X]$. -/
theorem cyclotomic_dvd_polyQFibonomial {m n d : ℕ} (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2)
    (hd : d ∈ (Nat.fib (m + n)).divisors.erase 1) :
    Polynomial.cyclotomic d ℚ ∣ polyQFibonomial ℚ (m + n) n := by
  have hmem := Finset.mem_erase.mp hd
  have hd1 : d ≠ 1 := hmem.1
  have hd_dvd : d ∣ Nat.fib (m + n) := (Nat.mem_divisors.mp hmem.2).1
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd_dvd
    exact (Nat.mem_divisors.mp hmem.2).2 hd_dvd
  have hd2 : 2 ≤ d := by omega
  have hr3 : 3 ≤ fibRankApparition d := three_le_fibRankApparition hd2
  have hrdvd : fibRankApparition d ∣ m + n :=
    (fibRankApparition_dvd_iff (by omega) (m + n)).mp hd_dvd
  have hfloor : (m + n) / fibRankApparition d =
      m / fibRankApparition d + n / fibRankApparition d + 1 :=
    add_div_eq_div_add_div_add_one hr3 hrdvd h
  have hp : Prime (Polynomial.cyclotomic d ℚ) := prime_cyclotomic_rat (by omega)
  have hprod : polyQFibonomial ℚ (m + n) n * (polyQFibFactorial ℚ n * polyQFibFactorial ℚ m) =
      polyQFibFactorial ℚ (m + n) := by
    simpa [polyQFibonomial_def, polyQFibFactorial_def, Nat.add_sub_cancel] using
      qFibonomial_mul_qFibFactorial (Polynomial.X : ℚ[X]) (Nat.le_add_left n m)
  have hem := congrArg (emultiplicity (Polynomial.cyclotomic d ℚ)) hprod
  rw [emultiplicity_mul hp, emultiplicity_mul hp,
    emultiplicity_cyclotomic_polyQFibFactorial hd2 n,
    emultiplicity_cyclotomic_polyQFibFactorial hd2 m,
    emultiplicity_cyclotomic_polyQFibFactorial hd2 (m + n), hfloor] at hem
  have hpos : 0 < emultiplicity (Polynomial.cyclotomic d ℚ) (polyQFibonomial ℚ (m + n) n) := by
    have heq : emultiplicity (Polynomial.cyclotomic d ℚ) (polyQFibonomial ℚ (m + n) n) = 1 := by
      have hfin : (n / fibRankApparition d + m / fibRankApparition d : ℕ∞) ≠ ⊤ := by simp
      have hcast :
          ((n / fibRankApparition d : ℕ) : ℕ∞) + ((m / fibRankApparition d : ℕ) : ℕ∞) =
            ((n / fibRankApparition d + m / fibRankApparition d : ℕ) : ℕ∞) := by
        norm_cast
      have hcast2 :
          ((m / fibRankApparition d + (n / fibRankApparition d + 1) : ℕ) : ℕ∞) =
            1 + ((n / fibRankApparition d + m / fibRankApparition d : ℕ) : ℕ∞) := by
        norm_cast
        omega
      rw [add_assoc, hcast, hcast2] at hem
      exact WithTop.add_right_cancel hfin hem
    rw [heq]
    decide
  exact dvd_of_emultiplicity_pos hpos

/-- Rational divisibility: whenever $\gcd(m, n) \in \{1, 2\}$,
$[F_{m + n}]_X \mid \binom{m + n}{n}_X^F$ in $\mathbb{Q}[X]$. -/
theorem polyQInt_fib_add_dvd_polyQFibonomial_rat {m n : ℕ}
    (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    polyQInt ℚ (Nat.fib (m + n)) ∣ polyQFibonomial ℚ (m + n) n := by
  have hpos : 0 < Nat.fib (m + n) := Nat.fib_pos.mpr (add_pos_of_gcd_one_or_two h)
  rw [polyQInt_eq_prod_cyclotomic ℚ hpos]
  refine Finset.prod_dvd_of_coprime ?_ fun d hd ↦ cyclotomic_dvd_polyQFibonomial h hd
  intro d₁ _ d₂ _ hne
  exact Polynomial.cyclotomic.isCoprime_rat hne

/-- **Bergeron–Ceballos–Küstner Divisibility**: over any ring `R`, if $\gcd(m, n) \in \{1, 2\}$,
then $[F_{m + n}]_X \mid \binom{m + n}{n}_X^F$ in $R[X]$. -/
theorem polyQInt_fib_add_dvd_polyQFibonomial (R : Type*) [Ring R] {m n : ℕ}
    (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    polyQInt R (Nat.fib (m + n)) ∣ polyQFibonomial R (m + n) n := by
  have hpos : 0 < Nat.fib (m + n) := Nat.fib_pos.mpr (add_pos_of_gcd_one_or_two h)
  have hZ : polyQInt ℤ (Nat.fib (m + n)) ∣ polyQFibonomial ℤ (m + n) n := by
    refine (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective
      (monic_polyQInt ℤ hpos)).mp ?_
    simpa [map_polyQInt, map_polyQFibonomial] using polyQInt_fib_add_dvd_polyQFibonomial_rat h
  simpa [map_polyQInt, map_polyQFibonomial] using Polynomial.map_dvd (Int.castRingHom R) hZ

end FloorAndCyclotomicMultiplicity

section FiboCatalanNumberAndPoly
open scoped _root_.Polynomial

/-- The FiboCatalan number $\mathcal{C}_{m, n} = \frac{1}{F_{m + n}} \binom{m + n}{n}^F$ in
$\mathbb{N}$ (defined via integer floor division). -/
noncomputable def fiboCatalan (m n : ℕ) : ℕ :=
  (polyQFibonomial ℕ (m + n) n).eval 1 / Nat.fib (m + n)

/-- Explicit unfolding of `PaperLib.QFibonomial.fiboCatalan`. -/
lemma fiboCatalan_def (m n : ℕ) :
    fiboCatalan m n = (polyQFibonomial ℕ (m + n) n).eval 1 / Nat.fib (m + n) := by rfl

private lemma eval_one_polyQFibonomial_int (m n : ℕ) :
    (polyQFibonomial ℤ (m + n) n).eval 1 =
      (((polyQFibonomial ℕ (m + n) n).eval 1 : ℕ) : ℤ) := by
  rw [← map_polyQFibonomial (Nat.castRingHom ℤ) (m + n) n]
  simpa using Polynomial.eval_map_apply (Nat.castRingHom ℤ)
    (p := polyQFibonomial ℕ (m + n) n) 1

/-- Clearing the denominator $F_{m + n}$: whenever $\gcd(m, n) \in \{1, 2\}$,
$\mathcal{C}_{m, n} F_{m + n} = \binom{m + n}{n}_X^F(1)$. -/
theorem fiboCatalan_mul_fib {m n : ℕ} (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    fiboCatalan m n * Nat.fib (m + n) = (polyQFibonomial ℕ (m + n) n).eval 1 := by
  have hZ : polyQInt ℤ (Nat.fib (m + n)) ∣ polyQFibonomial ℤ (m + n) n :=
    polyQInt_fib_add_dvd_polyQFibonomial ℤ h
  have hZe : (polyQInt ℤ (Nat.fib (m + n))).eval 1 ∣ (polyQFibonomial ℤ (m + n) n).eval 1 :=
    _root_.map_dvd (Polynomial.evalRingHom 1) hZ
  have hNe : Nat.fib (m + n) ∣ (polyQFibonomial ℕ (m + n) n).eval 1 := by
    have hq : (polyQInt ℤ (Nat.fib (m + n))).eval 1 = (Nat.fib (m + n) : ℤ) := by
      rw [eval_polyQInt, qInt_one_left]
    rw [hq, eval_one_polyQFibonomial_int] at hZe
    exact Int.natCast_dvd_natCast.mp hZe
  rw [fiboCatalan_def]
  exact Nat.div_mul_cancel hNe

/-- Symmetry of FiboCatalan numbers: $\mathcal{C}_{m, n} = \mathcal{C}_{n, m}$. -/
theorem fiboCatalan_symm (m n : ℕ) : fiboCatalan m n = fiboCatalan n m := by
  rw [fiboCatalan_def, fiboCatalan_def, eval_polyQFibonomial, eval_polyQFibonomial]
  have hsym := qFibonomial_sub_self (1 : ℕ) (Nat.le_add_left n m)
  rw [Nat.add_sub_cancel] at hsym
  rw [← hsym, add_comm m n]

/-- The universal $q$-FiboCatalan polynomial $\mathcal{C}_{m, n}(X) \in R[X]$ over any ring `R`,
defined as the base change of $\binom{m + n}{n}_X^F /_{\mathrm{monic}} [F_{m + n}]_X$ from
$\mathbb{Z}[X]$ to $R[X]$. -/
noncomputable def polyQFiboCatalan (R : Type*) [Ring R] (m n : ℕ) : R[X] :=
  ((polyQFibonomial ℤ (m + n) n) /ₘ (polyQInt ℤ (Nat.fib (m + n)))).map (Int.castRingHom R)

/-- Explicit unfolding of `PaperLib.QFibonomial.polyQFiboCatalan`. -/
lemma polyQFiboCatalan_def (R : Type*) [Ring R] (m n : ℕ) :
    polyQFiboCatalan R m n =
      ((polyQFibonomial ℤ (m + n) n) /ₘ (polyQInt ℤ (Nat.fib (m + n)))).map
        (Int.castRingHom R) := by rfl

private lemma polyQFiboCatalan_int (m n : ℕ) :
    polyQFiboCatalan ℤ m n =
      (polyQFibonomial ℤ (m + n) n) /ₘ (polyQInt ℤ (Nat.fib (m + n))) := by
  rw [polyQFiboCatalan_def, RingHom.eq_intCast' (Int.castRingHom ℤ)]
  simp

/-- Mapping `PaperLib.QFibonomial.polyQFiboCatalan` along a ring homomorphism $f : R \to+* S$
gives `PaperLib.QFibonomial.polyQFiboCatalan` over `S`. -/
@[simp, grind =] lemma map_polyQFiboCatalan {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (m n : ℕ) :
    (polyQFiboCatalan R m n).map f = polyQFiboCatalan S m n := by
  rw [polyQFiboCatalan_def, polyQFiboCatalan_def, Polynomial.map_map,
    RingHom.eq_intCast' (f.comp (Int.castRingHom R))]

/-- Universal denominator-cleared identity: whenever $\gcd(m, n) \in \{1, 2\}$,
$[F_{m + n}]_X \, \mathcal{C}_{m, n}(X) = \binom{m + n}{n}_X^F$ in $R[X]$ over any ring `R`. -/
theorem polyQInt_mul_polyQFiboCatalan (R : Type*) [Ring R] {m n : ℕ}
    (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    polyQInt R (Nat.fib (m + n)) * polyQFiboCatalan R m n = polyQFibonomial R (m + n) n := by
  have hZ : polyQInt ℤ (Nat.fib (m + n)) * polyQFiboCatalan ℤ m n =
      polyQFibonomial ℤ (m + n) n := by
    have hpos : 0 < Nat.fib (m + n) := Nat.fib_pos.mpr (add_pos_of_gcd_one_or_two h)
    have hmod :
        (polyQFibonomial ℤ (m + n) n) %ₘ (polyQInt ℤ (Nat.fib (m + n))) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (monic_polyQInt ℤ hpos)).mpr
        (polyQInt_fib_add_dvd_polyQFibonomial ℤ h)
    have hdiv := Polynomial.modByMonic_add_div
      (polyQFibonomial ℤ (m + n) n) (polyQInt ℤ (Nat.fib (m + n)))
    rw [hmod, zero_add, ← polyQFiboCatalan_int] at hdiv
    exact hdiv
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hZ
  simpa [Polynomial.map_mul, map_polyQInt, map_polyQFibonomial, map_polyQFiboCatalan] using hmap

/-- Fibonacci $q$-factorial clearing for `PaperLib.QFibonomial.polyQFiboCatalan`: whenever
$\gcd(m, n) \in \{1, 2\}$, $\mathcal{C}_{m, n}(X) ([F_n]_X^! [F_m]_X^!) = [F_{m + n - 1}]_X^!$
in $R[X]$ over any ring `R`. -/
theorem polyQFiboCatalan_mul_polyQFibFactorial (R : Type*) [Ring R] {m n : ℕ}
    (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    polyQFiboCatalan R m n * (polyQFibFactorial R n * polyQFibFactorial R m) =
      polyQFibFactorial R (m + n - 1) := by
  have hZ : polyQFiboCatalan ℤ m n * (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m) =
      polyQFibFactorial ℤ (m + n - 1) := by
    have hmn : 0 < m + n := add_pos_of_gcd_one_or_two h
    have hpos : 0 < Nat.fib (m + n) := Nat.fib_pos.mpr hmn
    have hmul : polyQInt ℤ (Nat.fib (m + n)) * polyQFiboCatalan ℤ m n =
        polyQFibonomial ℤ (m + n) n :=
      polyQInt_mul_polyQFiboCatalan ℤ h
    have hfac : polyQFibonomial ℤ (m + n) n * (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m) =
        polyQFibFactorial ℤ (m + n) := by
      simpa [polyQFibonomial_def, polyQFibFactorial_def, Nat.add_sub_cancel] using
        qFibonomial_mul_qFibFactorial (Polynomial.X : ℤ[X]) (Nat.le_add_left n m)
    have hstep : polyQFibFactorial ℤ (m + n) =
        polyQFibFactorial ℤ (m + n - 1) * polyQInt ℤ (Nat.fib (m + n)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmn.ne'
      rw [hk, Nat.succ_sub_one, polyQFibFactorial_succ]
    rw [← hmul] at hfac
    apply (isRegular_polyQInt ℤ hpos).left
    calc
      polyQInt ℤ (Nat.fib (m + n)) *
          (polyQFiboCatalan ℤ m n * (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m))
        = (polyQInt ℤ (Nat.fib (m + n)) * polyQFiboCatalan ℤ m n) *
            (polyQFibFactorial ℤ n * polyQFibFactorial ℤ m) := by ring
      _ = polyQFibFactorial ℤ (m + n) := hfac
      _ = polyQInt ℤ (Nat.fib (m + n)) * polyQFibFactorial ℤ (m + n - 1) := by
          rw [hstep, mul_comm]
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hZ
  simpa [Polynomial.map_mul, map_polyQFiboCatalan, map_polyQFibFactorial] using hmap

/-- Whenever $\gcd(m, n) \in \{1, 2\}$, the universal $q$-FiboCatalan polynomial
$\mathcal{C}_{m, n}(X) \in R[X]$ is monic over any ring `R`. -/
theorem monic_polyQFiboCatalan (R : Type*) [Ring R] {m n : ℕ}
    (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    (polyQFiboCatalan R m n).Monic := by
  have hpos : 0 < Nat.fib (m + n) := Nat.fib_pos.mpr (add_pos_of_gcd_one_or_two h)
  have hZ : (polyQFiboCatalan ℤ m n).Monic := by
    have hmul := polyQInt_mul_polyQFiboCatalan ℤ h
    exact (monic_polyQInt ℤ hpos).of_mul_monic_left
      (hmul.symm ▸ monic_polyQFibonomial ℤ (Nat.le_add_left n m))
  rw [← map_polyQFiboCatalan (Int.castRingHom R) m n]
  exact hZ.map (Int.castRingHom R)

/-- Over any nontrivial ring `R`, whenever $\gcd(m, n) \in \{1, 2\}$, the universal $q$-FiboCatalan
polynomial $\mathcal{C}_{m, n}(X) \in R[X]$ has exact degree
$F_{m + n + 1} + 2 - F_{m + 2} - F_{n + 2}$. -/
theorem natDegree_polyQFiboCatalan (R : Type*) [Ring R] [Nontrivial R] {m n : ℕ}
    (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    (polyQFiboCatalan R m n).natDegree =
      Nat.fib (m + n + 1) + 2 - Nat.fib (m + 2) - Nat.fib (n + 2) := by
  have hmn : 0 < m + n := add_pos_of_gcd_one_or_two h
  have hpos : 0 < Nat.fib (m + n) := Nat.fib_pos.mpr hmn
  have hdegZ : (polyQFiboCatalan ℤ m n).natDegree =
      Nat.fib (m + n + 1) + 2 - Nat.fib (m + 2) - Nat.fib (n + 2) := by
    have hmul := polyQInt_mul_polyQFiboCatalan ℤ h
    have hdeg := congrArg Polynomial.natDegree hmul
    rw [(monic_polyQInt ℤ hpos).natDegree_mul (monic_polyQFiboCatalan ℤ h),
      natDegree_polyQInt ℤ hpos, natDegree_polyQFibonomial ℤ m n] at hdeg
    have hfib : Nat.fib (m + n + 2) = Nat.fib (m + n) + Nat.fib (m + n + 1) := Nat.fib_add_two
    omega
  rw [← map_polyQFiboCatalan (Int.castRingHom R) m n,
    (monic_polyQFiboCatalan ℤ h).natDegree_map (Int.castRingHom R), hdegZ]

/-- Whenever $\gcd(m, n) \in \{1, 2\}$, the universal $q$-FiboCatalan polynomial
$\mathcal{C}_{m, n}(X) \in R[X]$ is palindromic at degree
$F_{m + n + 1} + 2 - F_{m + 2} - F_{n + 2}$ over any ring `R`. -/
theorem isPalindromicAt_polyQFiboCatalan (R : Type*) [Ring R] {m n : ℕ}
    (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    PaperLib.Polynomial.IsPalindromicAt
      (Nat.fib (m + n + 1) + 2 - Nat.fib (m + 2) - Nat.fib (n + 2))
      (polyQFiboCatalan R m n) := by
  let d : ℕ := Nat.fib (m + n + 1) + 2 - Nat.fib (m + 2) - Nat.fib (n + 2)
  have hZ : PaperLib.Polynomial.IsPalindromicAt d (polyQFiboCatalan ℤ m n) := by
    have hpos : 0 < Nat.fib (m + n) := Nat.fib_pos.mpr (add_pos_of_gcd_one_or_two h)
    have hdeg : (polyQFiboCatalan ℤ m n).natDegree = d := natDegree_polyQFiboCatalan ℤ h
    have hmul := polyQInt_mul_polyQFiboCatalan ℤ h
    have hdeg_sum : (Nat.fib (m + n) - 1) + d =
        Nat.fib (m + n + 2) + 1 - Nat.fib (m + 2) - Nat.fib (n + 2) := by
      have hdm := congrArg Polynomial.natDegree hmul
      rw [(monic_polyQInt ℤ hpos).natDegree_mul (monic_polyQFiboCatalan ℤ h),
        natDegree_polyQInt ℤ hpos, natDegree_polyQFibonomial ℤ m n, hdeg] at hdm
      exact hdm
    have hpal_q : PaperLib.Polynomial.IsPalindromicAt (Nat.fib (m + n) - 1)
        (polyQInt ℤ (Nat.fib (m + n))) :=
      isPalindromicAt_polyQInt ℤ (Nat.fib (m + n))
    have hpal_b := isPalindromicAt_polyQFibonomial ℤ m n
    refine PaperLib.Polynomial.isPalindromicAt_iff.mpr
      ⟨hdeg.le, (isRegular_polyQInt ℤ hpos).left ?_⟩
    calc
      polyQInt ℤ (Nat.fib (m + n)) * (polyQFiboCatalan ℤ m n).reflect d
        = (polyQInt ℤ (Nat.fib (m + n))).reflect (Nat.fib (m + n) - 1) *
            (polyQFiboCatalan ℤ m n).reflect d := by rw [hpal_q.reflect_eq]
      _ = (polyQInt ℤ (Nat.fib (m + n)) * polyQFiboCatalan ℤ m n).reflect
            ((Nat.fib (m + n) - 1) + d) :=
          (Polynomial.reflect_mul _ _ hpal_q.natDegree_le hdeg.le).symm
      _ = polyQInt ℤ (Nat.fib (m + n)) * polyQFiboCatalan ℤ m n := by
          rw [hmul, hdeg_sum, hpal_b.reflect_eq]
  rw [← map_polyQFiboCatalan (Int.castRingHom R) m n]
  exact hZ.map (Int.castRingHom R)

/-- Symmetry of universal $q$-FiboCatalan polynomials:
$\mathcal{C}_{m, n}(X) = \mathcal{C}_{n, m}(X)$ in $R[X]$. -/
theorem polyQFiboCatalan_symm (R : Type*) [Ring R] (m n : ℕ) :
    polyQFiboCatalan R m n = polyQFiboCatalan R n m := by
  have hsym := qFibonomial_sub_self (Polynomial.X : ℤ[X]) (Nat.le_add_left n m)
  rw [Nat.add_sub_cancel] at hsym
  rw [← polyQFibonomial_def, ← polyQFibonomial_def] at hsym
  rw [polyQFiboCatalan_def, polyQFiboCatalan_def, ← hsym, add_comm m n]

/-- Specialization at $X = 1$: whenever $\gcd(m, n) \in \{1, 2\}$, evaluating
$\mathcal{C}_{m, n}(X) \in R[X]$ at $1$ recovers the FiboCatalan number
$\mathcal{C}_{m, n}$ in `R`. -/
theorem eval_one_polyQFiboCatalan (R : Type*) [Ring R] {m n : ℕ}
    (h : Nat.gcd m n = 1 ∨ Nat.gcd m n = 2) :
    (polyQFiboCatalan R m n).eval 1 = (fiboCatalan m n : R) := by
  have hZ : (polyQFiboCatalan ℤ m n).eval 1 = (fiboCatalan m n : ℤ) := by
    have hpos : 0 < Nat.fib (m + n) := Nat.fib_pos.mpr (add_pos_of_gcd_one_or_two h)
    have hmul := congrArg (Polynomial.eval (1 : ℤ)) (polyQInt_mul_polyQFiboCatalan ℤ h)
    rw [Polynomial.eval_mul, eval_polyQInt, qInt_one_left] at hmul
    have hcat := congrArg (Nat.cast (R := ℤ)) (fiboCatalan_mul_fib h)
    rw [Nat.cast_mul, mul_comm (fiboCatalan m n : ℤ)] at hcat
    rw [eval_one_polyQFibonomial_int] at hmul
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hpos.ne') (hmul.trans hcat.symm)
  rw [← map_polyQFiboCatalan (Int.castRingHom R) m n]
  simpa [hZ] using Polynomial.eval_map_apply (Int.castRingHom R) (p := polyQFiboCatalan ℤ m n) 1

end FiboCatalanNumberAndPoly

section ConcreteWitnesses
open scoped _root_.Polynomial

/-- Positive $q$-FiboCatalan witness: $\mathcal{C}_{2, 3}(X) = 1 + X + X^2 \in \mathbb{Z}[X]$. -/
theorem polyQFiboCatalan_two_three :
    polyQFiboCatalan ℤ 2 3 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  have hgcd : Nat.gcd 2 3 = 1 ∨ Nat.gcd 2 3 = 2 := Or.inl (by decide)
  have hmul := polyQInt_mul_polyQFiboCatalan ℤ hgcd
  have h43 : polyQFibonomial ℤ 4 3 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    have hsym := qFibonomial_sub_self (Polynomial.X : ℤ[X]) (by decide : 3 ≤ 4)
    rw [← polyQFibonomial_def, ← polyQFibonomial_def] at hsym
    rw [← hsym, polyQFibonomial_one_right, show Nat.fib 4 = 3 by decide, polyQInt_def, qInt_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have h53 : polyQFibonomial ℤ 5 3 =
      polyQInt ℤ (Nat.fib (2 + 3)) * (1 + Polynomial.X + Polynomial.X ^ 2) := by
    rw [polyQFibonomial_succ_succ, ite_eq_left (by decide : 2 ≤ 4),
      show (4 : ℕ) - 2 + 1 = 3 by rfl, show (4 : ℕ) - 2 = 2 by rfl,
      polyQFibonomial_four_two, h43, show Nat.fib 3 = 2 by decide, Nat.fib_two,
      show Nat.fib (2 + 3) = 5 by decide, polyQInt_def, qInt_def, qInt_def, qInt_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  apply (isRegular_polyQInt ℤ (by decide : 0 < Nat.fib (2 + 3))).left
  exact hmul.trans h53

/-- Symmetric positive $q$-FiboCatalan witness:
$\mathcal{C}_{3, 2}(X) = 1 + X + X^2 \in \mathbb{Z}[X]$. -/
theorem polyQFiboCatalan_three_two :
    polyQFiboCatalan ℤ 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [polyQFiboCatalan_symm]
  exact polyQFiboCatalan_two_three

/-- Sharpness counterexample: when $\gcd(3, 3) = 3 \notin \{1, 2\}$, $[F_6]_X$ does not divide
$\binom{6}{3}_X^F$ in $\mathbb{Z}[X]$. -/
theorem not_polyQInt_fib_add_dvd_polyQFibonomial_three_three :
    ¬ (polyQInt ℤ (Nat.fib (3 + 3)) ∣ polyQFibonomial ℤ (3 + 3) 3) := by
  intro hdvd
  have heval := _root_.map_dvd (Polynomial.evalRingHom (1 : ℤ)) hdvd
  have hfac :
      (polyQFibonomial ℤ (3 + 3) 3).eval 1 *
          ((polyQFibFactorial ℤ 3).eval 1 * (polyQFibFactorial ℤ 3).eval 1) =
        (polyQFibFactorial ℤ 6).eval 1 := by
    have h := congrArg (Polynomial.eval (1 : ℤ))
      (qFibonomial_mul_qFibFactorial (Polynomial.X : ℤ[X]) (by decide : 3 ≤ 6))
    simpa [polyQFibonomial_def, polyQFibFactorial_def, Polynomial.eval_mul] using h
  have hf3 : (polyQFibFactorial ℤ 3).eval 1 = 2 := by
    rw [eval_polyQFibFactorial, qFibFactorial_one_left]
    simp only [fibFactorial_succ, fibFactorial_zero]
    decide
  have hf6 : (polyQFibFactorial ℤ 6).eval 1 = 240 := by
    rw [eval_polyQFibFactorial, qFibFactorial_one_left]
    simp only [fibFactorial_succ, fibFactorial_zero]
    decide
  rw [hf3, hf6] at hfac
  have hb : (polyQFibonomial ℤ (3 + 3) 3).eval 1 = 60 := by omega
  have hq : (polyQInt ℤ (Nat.fib (3 + 3))).eval 1 = 8 := by
    rw [eval_polyQInt, qInt_one_left]
    decide
  dsimp only [Polynomial.coe_evalRingHom] at heval
  rw [hq, hb] at heval
  omega

end ConcreteWitnesses

end PaperLib.QFibonomial
