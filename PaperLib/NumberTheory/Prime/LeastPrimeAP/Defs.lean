module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Order.Bounds.Defs

import Mathlib.Order.Bounds.Basic

/-!
# Least Prime in an Arithmetic Progression and Linnik's Function

This module defines the least prime in an arithmetic progression `PaperLib.Nat.leastPrimeAP n a`
($p(n, a)$) via Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_modEq`) and the maximum least
prime over reduced residue classes `PaperLib.Nat.maxLeastPrimeAP n` ($P(n)$), together with their
order-theoretic characterizations, congruence invariance, structural lower bounds, parity-doubling
monotonicity, and exact small-modulus evaluations.

## Main definitions

- `PaperLib.Nat.leastPrimeAP`: least prime $p \equiv a \pmod{n}$ when $n > 0$ and
  $\gcd(a, n) = 1$, totalized to $0$ outside its domain.
- `PaperLib.Nat.maxLeastPrimeAP`: Linnik's extremal function
  $P(n) = \max_{\gcd(a, n) = 1} p(n, a)$, totalized to $0$ at $n = 0$.

## Main results

- `PaperLib.Nat.isLeast_leastPrimeAP`, `PaperLib.Nat.prime_leastPrimeAP`,
  `PaperLib.Nat.modEq_leastPrimeAP`, `PaperLib.Nat.leastPrimeAP_le_of_prime_modEq`,
  `PaperLib.Nat.leastPrimeAP_eq_of_isLeast`, `PaperLib.Nat.leastPrimeAP_eq_iff`: `IsLeast`
  characterization and uniqueness API for `PaperLib.Nat.leastPrimeAP`.
- `PaperLib.Nat.leastPrimeAP_mod`, `PaperLib.Nat.leastPrimeAP_congr`,
  `PaperLib.Nat.two_le_leastPrimeAP`, `PaperLib.Nat.leastPrimeAP_pos`,
  `PaperLib.Nat.n_add_one_le_leastPrimeAP_one`, `PaperLib.Nat.leastPrimeAP_one`,
  `PaperLib.Nat.leastPrimeAP_two_odd`: congruence invariance, lower bounds, and base evaluations at
  $n = 1, 2$.
- `PaperLib.Nat.leastPrimeAP_le_maxLeastPrimeAP`,
  `PaperLib.Nat.exists_coprime_lt_maxLeastPrimeAP_eq`, `PaperLib.Nat.isGreatest_maxLeastPrimeAP`,
  `PaperLib.Nat.maxLeastPrimeAP_le_iff`, `PaperLib.Nat.maxLeastPrimeAP_prime`,
  `PaperLib.Nat.two_le_maxLeastPrimeAP`, `PaperLib.Nat.n_add_one_le_maxLeastPrimeAP`,
  `PaperLib.Nat.maxLeastPrimeAP_le_two_mul_of_odd`: `IsGreatest` characterization, primality,
  lower bound $n + 1 \le P(n)$ ($n \ge 2$), and odd-modulus doubling monotonicity
  $P(n) \le P(2n)$.
- `PaperLib.Nat.maxLeastPrimeAP_zero`, `PaperLib.Nat.maxLeastPrimeAP_one`,
  `PaperLib.Nat.maxLeastPrimeAP_two`, `PaperLib.Nat.maxLeastPrimeAP_three`,
  `PaperLib.Nat.maxLeastPrimeAP_four`, `PaperLib.Nat.maxLeastPrimeAP_five`,
  `PaperLib.Nat.maxLeastPrimeAP_six`: exact small values $P(0) = 0$, $P(1) = 2$, $P(2) = 3$,
  $P(3) = 7$, $P(4) = 5$, $P(5) = 19$, and $P(6) = 7$.

## References

- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press (2006), DOI: `10.1017/cbo9780511618314`.
- D. R. Heath-Brown, *Zero-free regions for Dirichlet $L$-functions, and the least prime in an
  arithmetic progression*, Proc. London Math. Soc. (3) **64** (1992), 265–338,
  DOI: `10.1112/plms/s3-64.2.265`.
- S. S. Wagstaff, Jr., *Greatest of the least primes in arithmetic progressions having a given
  modulus*, Math. Comp. **33** (1979), no. 147, 1073–1080, DOI: `10.1090/s0025-5718-1979-0528061-7`.
-/

public section

namespace PaperLib.Nat

/-! ### Least prime in an arithmetic progression -/

/-- The least prime $p \equiv a \pmod{n}$ when $n > 0$ and $\gcd(a, n) = 1$, and `0` otherwise. -/
noncomputable def leastPrimeAP (n a : ℕ) : ℕ :=
  if h : 0 < n ∧ a.Coprime n then
    Nat.find (p := fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD n])
      (let ⟨p, _, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 h.1.ne' h.2
       ⟨p, hp, hmod⟩)
  else 0

/-- Definitional formula for `PaperLib.Nat.leastPrimeAP`. -/
theorem leastPrimeAP_def (n a : ℕ) :
    leastPrimeAP n a =
      if h : 0 < n ∧ a.Coprime n then
        Nat.find (p := fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD n])
          (let ⟨p, _, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 h.1.ne' h.2
           ⟨p, hp, hmod⟩)
      else 0 := by
  rfl

/-- At modulus `0`, `PaperLib.Nat.leastPrimeAP` takes the default value `0`. -/
@[simp]
theorem leastPrimeAP_zero (a : ℕ) : leastPrimeAP 0 a = 0 := by
  simp [leastPrimeAP_def]

/-- When `a` is not coprime to `n`, `PaperLib.Nat.leastPrimeAP n a` takes the default value `0`. -/
@[simp]
theorem leastPrimeAP_of_not_coprime {n a : ℕ} (h : ¬ a.Coprime n) : leastPrimeAP n a = 0 := by
  simp [leastPrimeAP_def, h]

/-- For `0 < n` and `a.Coprime n`, `PaperLib.Nat.leastPrimeAP n a` is the least prime congruent
to `a` modulo `n`. -/
theorem isLeast_leastPrimeAP {n a : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    IsLeast {p : ℕ | p.Prime ∧ p ≡ a [MOD n]} (leastPrimeAP n a) := by
  rw [leastPrimeAP_def, dite_eq_left ⟨hn, hcop⟩]
  exact ⟨Nat.find_spec _, fun _ hq ↦ Nat.find_min' _ hq⟩

/-- For `0 < n` and `a.Coprime n`, `PaperLib.Nat.leastPrimeAP n a` is prime. -/
theorem prime_leastPrimeAP {n a : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    (leastPrimeAP n a).Prime :=
  (isLeast_leastPrimeAP hn hcop).1.1

/-- For `0 < n` and `a.Coprime n`, `PaperLib.Nat.leastPrimeAP n a` is congruent to `a`
modulo `n`. -/
theorem modEq_leastPrimeAP {n a : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    leastPrimeAP n a ≡ a [MOD n] :=
  (isLeast_leastPrimeAP hn hcop).1.2

/-- Any prime `p ≡ a [MOD n]` bounds `PaperLib.Nat.leastPrimeAP n a` from above. -/
theorem leastPrimeAP_le_of_prime_modEq {n a p : ℕ} (hp : p.Prime) (hmod : p ≡ a [MOD n]) :
    leastPrimeAP n a ≤ p := by
  by_cases h : 0 < n ∧ a.Coprime n
  · exact (isLeast_leastPrimeAP h.1 h.2).2 ⟨hp, hmod⟩
  · simp [leastPrimeAP_def, h]

/-- Characterization of `PaperLib.Nat.leastPrimeAP n a` by an explicit `IsLeast` witness when
`0 < n` and `a.Coprime n`. -/
theorem leastPrimeAP_eq_of_isLeast {n a p : ℕ} (hn : 0 < n) (hcop : a.Coprime n)
    (hp : IsLeast {q : ℕ | q.Prime ∧ q ≡ a [MOD n]} p) : leastPrimeAP n a = p :=
  (isLeast_leastPrimeAP hn hcop).unique hp

/-- `PaperLib.Nat.leastPrimeAP n a = p` if and only if `p` is the least prime congruent to `a`
modulo `n`, for `0 < n` and `a.Coprime n`. -/
theorem leastPrimeAP_eq_iff {n a p : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    leastPrimeAP n a = p ↔ IsLeast {q : ℕ | q.Prime ∧ q ≡ a [MOD n]} p :=
  ⟨fun h ↦ h ▸ isLeast_leastPrimeAP hn hcop, leastPrimeAP_eq_of_isLeast hn hcop⟩

/-- Congruence invariance of `PaperLib.Nat.leastPrimeAP` in the residue parameter. -/
theorem leastPrimeAP_congr {n a b : ℕ} (h : a ≡ b [MOD n]) :
    leastPrimeAP n a = leastPrimeAP n b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcop_iff : a.Coprime n ↔ b.Coprime n := by
      simp only [Nat.coprime_iff_gcd_eq_one, h.gcd_eq]
    by_cases ha : a.Coprime n
    · have hb : b.Coprime n := hcop_iff.mp ha
      refine leastPrimeAP_eq_of_isLeast hn ha ?_
      have hs : {q : ℕ | q.Prime ∧ q ≡ a [MOD n]} = {q : ℕ | q.Prime ∧ q ≡ b [MOD n]} := by
        ext q
        exact and_congr_right fun _ ↦ ⟨fun hqa ↦ hqa.trans h, fun hqb ↦ hqb.trans h.symm⟩
      rw [hs]
      exact isLeast_leastPrimeAP hn hb
    · have hb : ¬ b.Coprime n := fun hb ↦ ha (hcop_iff.mpr hb)
      simp [ha, hb]

/-- Reducing the residue parameter modulo `n` does not change `PaperLib.Nat.leastPrimeAP`. -/
theorem leastPrimeAP_mod (n a : ℕ) : leastPrimeAP n (a % n) = leastPrimeAP n a :=
  leastPrimeAP_congr (Nat.mod_modEq a n)

/-- For `0 < n` and `a.Coprime n`, `2 ≤ PaperLib.Nat.leastPrimeAP n a`. -/
theorem two_le_leastPrimeAP {n a : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    2 ≤ leastPrimeAP n a :=
  (prime_leastPrimeAP hn hcop).two_le

/-- For `0 < n` and `a.Coprime n`, `PaperLib.Nat.leastPrimeAP n a` is positive. -/
theorem leastPrimeAP_pos {n a : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    0 < leastPrimeAP n a :=
  (prime_leastPrimeAP hn hcop).pos

/-- For every modulus `n ≥ 2`, the least prime congruent to `1` modulo `n` is at least `n + 1`. -/
theorem n_add_one_le_leastPrimeAP_one {n : ℕ} (hn : 2 ≤ n) :
    n + 1 ≤ leastPrimeAP n 1 := by
  have hn0 : 0 < n := by omega
  have hcop : (1 : ℕ).Coprime n := Nat.coprime_one_left n
  have h2 : 2 ≤ leastPrimeAP n 1 := two_le_leastPrimeAP hn0 hcop
  have hmod : leastPrimeAP n 1 % n = 1 % n := modEq_leastPrimeAP hn0 hcop
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hmod
  have hdiv : leastPrimeAP n 1 / n ≠ 0 := by
    intro h0
    have hdm := Nat.div_add_mod (leastPrimeAP n 1) n
    rw [h0, hmod, mul_zero, zero_add] at hdm
    omega
  have hdm := Nat.div_add_mod (leastPrimeAP n 1) n
  have hmul : n ≤ n * (leastPrimeAP n 1 / n) := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hdiv)
  omega

/-- Modulo `1`, the least prime in every residue class is `2`. -/
@[simp]
theorem leastPrimeAP_one (a : ℕ) : leastPrimeAP 1 a = 2 := by
  refine leastPrimeAP_eq_of_isLeast Nat.one_pos (Nat.coprime_one_right a) ?_
  exact ⟨⟨Nat.prime_two, Nat.modEq_one⟩, fun _ ⟨hq, _⟩ ↦ hq.two_le⟩

/-- Modulo `2`, the least prime in every odd residue class is `3`. -/
theorem leastPrimeAP_two_odd {a : ℕ} (ha : Odd a) : leastPrimeAP 2 a = 3 := by
  have ha_mod : a % 2 = 1 := Nat.odd_iff.mp ha
  have hcop : a.Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, ← (Nat.mod_modEq a 2).gcd_eq, ha_mod]
    decide
  refine leastPrimeAP_eq_of_isLeast (by decide) hcop ⟨⟨Nat.prime_three, ?_⟩, fun q ⟨hq, hqm⟩ ↦ ?_⟩
  · change 3 % 2 = a % 2
    omega
  · have hq2 : q ≠ 2 := by
      intro h2
      subst h2
      change 2 % 2 = a % 2 at hqm
      omega
    have := hq.two_le
    omega

/-! ### Linnik's extremal least prime function -/

/-- The maximum least prime `P(n) = max {p(n, a) : a < n, gcd(a, n) = 1}` over reduced residue
classes modulo `n`, totalized to `0` at `n = 0`. -/
noncomputable def maxLeastPrimeAP (n : ℕ) : ℕ :=
  if n = 0 then 0 else ((Finset.range n).filter (fun a ↦ a.Coprime n)).sup (leastPrimeAP n)

/-- Definitional formula for `PaperLib.Nat.maxLeastPrimeAP`. -/
theorem maxLeastPrimeAP_def (n : ℕ) :
    maxLeastPrimeAP n =
      if n = 0 then 0
      else ((Finset.range n).filter (fun a ↦ a.Coprime n)).sup (leastPrimeAP n) := by
  rfl

/-- Boundary value `maxLeastPrimeAP 0 = 0`. -/
@[simp]
theorem maxLeastPrimeAP_zero : maxLeastPrimeAP 0 = 0 := by
  simp [maxLeastPrimeAP_def]

/-- Base value `maxLeastPrimeAP 1 = 2`. -/
@[simp]
theorem maxLeastPrimeAP_one : maxLeastPrimeAP 1 = 2 := by
  rw [maxLeastPrimeAP_def, ite_eq_right (by decide)]
  have hs : (Finset.range 1).filter (fun a ↦ a.Coprime 1) = {0} := by decide
  rw [hs, Finset.sup_singleton, leastPrimeAP_one]

/-- Base value `maxLeastPrimeAP 2 = 3`. -/
theorem maxLeastPrimeAP_two : maxLeastPrimeAP 2 = 3 := by
  rw [maxLeastPrimeAP_def, ite_eq_right (by decide)]
  have hs : (Finset.range 2).filter (fun a ↦ a.Coprime 2) = {1} := by decide
  rw [hs, Finset.sup_singleton]
  exact leastPrimeAP_two_odd odd_one

/-- For `0 < n` and `a.Coprime n`,
`PaperLib.Nat.leastPrimeAP n a ≤ PaperLib.Nat.maxLeastPrimeAP n`. -/
theorem leastPrimeAP_le_maxLeastPrimeAP {n a : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    leastPrimeAP n a ≤ maxLeastPrimeAP n := by
  rw [← leastPrimeAP_mod, maxLeastPrimeAP_def, ite_eq_right hn.ne']
  refine Finset.le_sup (f := leastPrimeAP n) ?_
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt a hn, ?_⟩
  simpa only [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq a n).gcd_eq] using hcop

/-- For `0 < n`, `PaperLib.Nat.maxLeastPrimeAP n` is attained by some `a < n` coprime to `n`. -/
theorem exists_coprime_lt_maxLeastPrimeAP_eq {n : ℕ} (hn : 0 < n) :
    ∃ a < n, a.Coprime n ∧ maxLeastPrimeAP n = leastPrimeAP n a := by
  have hne : ((Finset.range n).filter (fun a ↦ a.Coprime n)).Nonempty := by
    refine ⟨1 % n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt 1 hn), ?_⟩⟩
    simpa only [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq 1 n).gcd_eq] using
      Nat.coprime_one_left n
  obtain ⟨a, ha, heq⟩ :=
    Finset.exists_mem_eq_sup ((Finset.range n).filter (fun a ↦ a.Coprime n)) hne (leastPrimeAP n)
  rw [Finset.mem_filter, Finset.mem_range] at ha
  refine ⟨a, ha.1, ha.2, ?_⟩
  rw [maxLeastPrimeAP_def, ite_eq_right hn.ne', heq]

/-- For `0 < n`, `PaperLib.Nat.maxLeastPrimeAP n` is the greatest element of
`leastPrimeAP n '' {a | a < n ∧ a.Coprime n}`. -/
theorem isGreatest_maxLeastPrimeAP {n : ℕ} (hn : 0 < n) :
    IsGreatest ((fun a ↦ leastPrimeAP n a) '' {a : ℕ | a < n ∧ a.Coprime n})
      (maxLeastPrimeAP n) := by
  constructor
  · obtain ⟨a, ha, hcop, heq⟩ := exists_coprime_lt_maxLeastPrimeAP_eq hn
    exact ⟨a, ⟨ha, hcop⟩, heq.symm⟩
  · rintro _ ⟨a, ⟨_, hcop⟩, rfl⟩
    exact leastPrimeAP_le_maxLeastPrimeAP hn hcop

/-- Upper-bound characterization of `PaperLib.Nat.maxLeastPrimeAP`: `maxLeastPrimeAP n ≤ m` holds
if and only if `leastPrimeAP n a ≤ m` for every `a < n` coprime to `n`. -/
theorem maxLeastPrimeAP_le_iff {n m : ℕ} :
    maxLeastPrimeAP n ≤ m ↔ ∀ a < n, a.Coprime n → leastPrimeAP n a ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [maxLeastPrimeAP_def, ite_eq_right hn.ne', Finset.sup_le_iff]
    simp only [Finset.mem_filter, Finset.mem_range, and_imp]

/-- For `0 < n`, `PaperLib.Nat.maxLeastPrimeAP n` is prime. -/
theorem maxLeastPrimeAP_prime {n : ℕ} (hn : 0 < n) : (maxLeastPrimeAP n).Prime := by
  obtain ⟨a, _, hcop, heq⟩ := exists_coprime_lt_maxLeastPrimeAP_eq hn
  rw [heq]
  exact prime_leastPrimeAP hn hcop

/-- For `0 < n`, `2 ≤ PaperLib.Nat.maxLeastPrimeAP n`. -/
theorem two_le_maxLeastPrimeAP {n : ℕ} (hn : 0 < n) : 2 ≤ maxLeastPrimeAP n :=
  (maxLeastPrimeAP_prime hn).two_le

/-- For every modulus `n ≥ 2`, `n + 1 ≤ PaperLib.Nat.maxLeastPrimeAP n`. -/
theorem n_add_one_le_maxLeastPrimeAP {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ maxLeastPrimeAP n :=
  (n_add_one_le_leastPrimeAP_one hn).trans
    (leastPrimeAP_le_maxLeastPrimeAP (by omega) (Nat.coprime_one_left n))

/-- Doubling monotonicity for odd moduli: if `0 < n` and `Odd n`, then
`PaperLib.Nat.maxLeastPrimeAP n ≤ PaperLib.Nat.maxLeastPrimeAP (2 * n)`. -/
theorem maxLeastPrimeAP_le_two_mul_of_odd {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    maxLeastPrimeAP n ≤ maxLeastPrimeAP (2 * n) := by
  obtain ⟨a, _, hcop, heq⟩ := exists_coprime_lt_maxLeastPrimeAP_eq hn
  rw [heq]
  have hodd_or : Odd a ∨ Odd (a + n) := by
    obtain ⟨k, hk⟩ := hodd
    rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ha
    · exact Or.inr ⟨m + k, by omega⟩
    · exact Or.inl ha
  obtain ⟨b, hb_mod, hb_odd⟩ : ∃ b : ℕ, b ≡ a [MOD n] ∧ Odd b := by
    rcases hodd_or with ha | han
    · exact ⟨a, Nat.ModEq.rfl, ha⟩
    · refine ⟨a + n, ?_, han⟩
      change (a + n) % n = a % n
      simp
  have hb_cop_n : b.Coprime n := by
    simpa only [Nat.coprime_iff_gcd_eq_one, hb_mod.gcd_eq] using hcop
  have hb_cop_two : b.Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, ← (Nat.mod_modEq b 2).gcd_eq, Nat.odd_iff.mp hb_odd]
    decide
  have hb_cop : b.Coprime (2 * n) := hb_cop_two.mul_right hb_cop_n
  have hn2 : 0 < 2 * n := by omega
  have hp : (leastPrimeAP (2 * n) b).Prime := prime_leastPrimeAP hn2 hb_cop
  have hmod_2n : leastPrimeAP (2 * n) b ≡ b [MOD 2 * n] := modEq_leastPrimeAP hn2 hb_cop
  have hmod_n : leastPrimeAP (2 * n) b ≡ a [MOD n] :=
    (hmod_2n.of_mul_left 2).trans hb_mod
  exact (leastPrimeAP_le_of_prime_modEq hp hmod_n).trans
    (leastPrimeAP_le_maxLeastPrimeAP hn2 hb_cop)

/-! ### Exact small-modulus evaluations of `maxLeastPrimeAP` -/

private lemma maxLeastPrimeAP_eq_of_witness {n a p : ℕ} (w : ℕ → ℕ) (hn : 0 < n)
    (hcop : a.Coprime n) (hp : p.Prime) (hmod : p ≡ a [MOD n])
    (hmin : ∀ q < p, ¬ (q.Prime ∧ q ≡ a [MOD n]))
    (hupper : ∀ b < n, b.Coprime n → w b ≤ p ∧ (w b).Prime ∧ w b ≡ b [MOD n]) :
    maxLeastPrimeAP n = p := by
  apply le_antisymm
  · rw [maxLeastPrimeAP_le_iff]
    intro b hb hbcop
    obtain ⟨hwb_le, hwb_prime, hwb_mod⟩ := hupper b hb hbcop
    exact (leastPrimeAP_le_of_prime_modEq hwb_prime hwb_mod).trans hwb_le
  · have hna : leastPrimeAP n a = p := by
      refine leastPrimeAP_eq_of_isLeast hn hcop ⟨⟨hp, hmod⟩, fun q ⟨hq, hqm⟩ ↦ ?_⟩
      by_contra! hlt
      exact hmin q hlt ⟨hq, hqm⟩
    rw [← hna]
    exact leastPrimeAP_le_maxLeastPrimeAP hn hcop

/-- Exact evaluation `maxLeastPrimeAP 3 = 7`. -/
theorem maxLeastPrimeAP_three : maxLeastPrimeAP 3 = 7 :=
  maxLeastPrimeAP_eq_of_witness (n := 3) (a := 1) (p := 7) (fun b ↦ if b = 1 then 7 else 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `maxLeastPrimeAP 4 = 5`. -/
theorem maxLeastPrimeAP_four : maxLeastPrimeAP 4 = 5 :=
  maxLeastPrimeAP_eq_of_witness (n := 4) (a := 1) (p := 5) (fun b ↦ if b = 1 then 5 else 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `maxLeastPrimeAP 5 = 19`. -/
theorem maxLeastPrimeAP_five : maxLeastPrimeAP 5 = 19 :=
  maxLeastPrimeAP_eq_of_witness (n := 5) (a := 4) (p := 19)
    (fun b ↦ match b with | 1 => 11 | 2 => 2 | 3 => 3 | _ => 19)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact evaluation `maxLeastPrimeAP 6 = 7`. -/
theorem maxLeastPrimeAP_six : maxLeastPrimeAP 6 = 7 :=
  maxLeastPrimeAP_eq_of_witness (n := 6) (a := 1) (p := 7) (fun b ↦ if b = 1 then 7 else 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end PaperLib.Nat
