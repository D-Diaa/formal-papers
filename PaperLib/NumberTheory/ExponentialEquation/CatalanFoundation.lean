module

public import PaperLib.NumberTheory.ExponentialEquation.CatalanFoundation.CasselsDivisibility
public import PaperLib.NumberTheory.ExponentialEquation.CatalanFoundation.DoubleWieferich
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.NumberTheory.ExponentialEquation.CatalanFoundation.RealCyclotomicRunge
import PaperLib.NumberTheory.ExponentialEquation.CatalanFoundation.SmallExponents
import Mathlib.Tactic.NormNum.Prime

/-!
# Catalan's Equation: Small-Prime Exclusion and Mihăilescu Synthesis

Fast computable modular exponentiation for ruling out small double Wieferich pairs, unconditional
small-prime exclusion for prime-exponent Catalan solutions $x^p - y^q = 1$, complete even-exponent
classification, full natural-number prime-exponent reduction, and combined double Wieferich,
Cassels, and real cyclotomic Selmer obstructions, proved under standard Lean axioms.

## Main declarations

- `CatalanFoundation.powMod`, `CatalanFoundation.powMod_eq`,
  `CatalanFoundation.smallOddPrimes100`, `CatalanFoundation.mem_smallOddPrimes100_iff`.
- `CatalanFoundation.not_isDoubleWieferichPair_of_lt_100`,
  `CatalanFoundation.no_catalan_of_cassels_lt_100`,
  `CatalanFoundation.no_positive_catalan_of_lt_two_mul_lt_100`.
- `CatalanFoundation.catalan_even_exp_classification`,
  `CatalanFoundation.catalan_two_prime_excluded_of_mod_eight`.
- `CatalanFoundation.catalan_nat_reduction`.
- `CatalanFoundation.catalan_prime_obstruction_package`,
  `CatalanFoundation.catalan_realCyclotomic_selmer_synthesis`.
- Non-degenerate and sharpness witnesses:
  `CatalanFoundation.catalan_nat_reduction_witness_three_two`,
  `CatalanFoundation.catalan_two_five_impossible`,
  `CatalanFoundation.catalan_five_seven_impossible`,
  `CatalanFoundation.exists_doubleWieferichPair_ge_100`.
-/

public section

namespace CatalanFoundation

open NumberField

/-! ### 1. Fast Modular Exponentiation and Small-Prime Double Wieferich Exclusion -/

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let r := powModFuel fuel a (e / 2) m
      let r2 := r * r % m
      if e % 2 = 0 then r2 else r2 * a % m

private theorem powModFuel_eq (fuel a e m : ℕ) (h : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    rw [powModFuel]
    split_ifs with h0 hpar
    · subst h0
      simp
    · dsimp only
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at h
        omega
      rw [ih (e / 2) hdiv, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · dsimp only
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at h
        omega
      rw [ih (e / 2) hdiv, ← Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m, Nat.mod_mul_mod,
        ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

/-- Fast binary modular exponentiation computing $a^e \bmod m$. -/
def powMod (a e m : ℕ) : ℕ :=
  powModFuel e a e m

/-- Correctness of `powMod`: `powMod a e m = a ^ e % m` for all natural numbers `a, e, m`. -/
@[simp, grind =] theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m :=
  powModFuel_eq e a e m Nat.lt_two_pow_self

/-- The list of all odd primes strictly less than $100$. -/
def smallOddPrimes100 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- Definitional unfolding of `smallOddPrimes100`. -/
theorem smallOddPrimes100_def :
    smallOddPrimes100 =
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97] := by
  rfl

private def isSieved100 (n : ℕ) : Bool :=
  n < 3 || n % 2 == 0 || (3 < n && n % 3 == 0) || (5 < n && n % 5 == 0) ||
    (7 < n && n % 7 == 0) || smallOddPrimes100.contains n

private theorem all_isSieved100 : (List.range 100).all isSieved100 = true := by
  decide

private theorem prime_not_mod_eq_zero {p d : ℕ} (hp : p.Prime) (hd1 : 1 < d) (hdp : d < p) :
    p % d ≠ 0 := by
  intro hmod
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private theorem all_mem_smallOddPrimes100_spec :
    ∀ p ∈ smallOddPrimes100, p.Prime ∧ 3 ≤ p ∧ p < 100 := by
  intro p hp
  simp only [smallOddPrimes100, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by omega, by omega⟩

/-- Membership characterization for `smallOddPrimes100`: `p ∈ smallOddPrimes100` if and only if
`p` is an odd prime strictly less than $100$. -/
@[simp] theorem mem_smallOddPrimes100_iff {p : ℕ} :
    p ∈ smallOddPrimes100 ↔ p.Prime ∧ 3 ≤ p ∧ p < 100 := by
  constructor
  · exact all_mem_smallOddPrimes100_spec p
  · rintro ⟨hp, hp3, hp100⟩
    have hs : isSieved100 p = true :=
      List.all_eq_true.mp all_isSieved100 p (List.mem_range.mpr hp100)
    have h2 : p % 2 ≠ 0 := prime_not_mod_eq_zero hp (by omega) (by omega)
    have h3 : ¬ (3 < p ∧ p % 3 = 0) := fun ⟨hlt, hmod⟩ ↦
      prime_not_mod_eq_zero hp (by omega) hlt hmod
    have h5 : ¬ (5 < p ∧ p % 5 = 0) := fun ⟨hlt, hmod⟩ ↦
      prime_not_mod_eq_zero hp (by omega) hlt hmod
    have h7 : ¬ (7 < p ∧ p % 7 = 0) := fun ⟨hlt, hmod⟩ ↦
      prime_not_mod_eq_zero hp (by omega) hlt hmod
    have hcont : smallOddPrimes100.contains p = true := by
      simp only [isSieved100, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hs
      rcases hs with ((((h | h) | h) | h) | h) | h
      · omega
      · exact absurd h h2
      · exact absurd h h3
      · exact absurd h h5
      · exact absurd h h7
      · exact h
    exact List.contains_iff_mem.mp hcont

private def smallPrimes100 : List ℕ :=
  2 :: smallOddPrimes100

private theorem mem_smallPrimes100_of_prime {p : ℕ} (hp : p.Prime) (hp100 : p < 100) :
    p ∈ smallPrimes100 := by
  by_cases hp2 : p = 2
  · simp [smallPrimes100, hp2]
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact List.mem_cons_of_mem 2 (mem_smallOddPrimes100_iff.mpr ⟨hp, hp3, hp100⟩)

private theorem all_notDoubleWieferich100 :
    smallPrimes100.all (fun p ↦ smallPrimes100.all (fun q ↦
      q ≤ p || powMod p (q - 1) (q * q) != 1 || powMod q (p - 1) (p * p) != 1)) = true := by
  decide

private theorem not_isDoubleWieferichPair_of_lt_100_aux {p q : ℕ}
    (hp : p < 100) (hq : q < 100) (hpq : p < q) : ¬ IsDoubleWieferichPair p q := by
  intro h
  have hp_mem : p ∈ smallPrimes100 := mem_smallPrimes100_of_prime h.1 hp
  have hq_mem : q ∈ smallPrimes100 := mem_smallPrimes100_of_prime h.2.1 hq
  have hchk :=
    List.all_eq_true.mp (List.all_eq_true.mp all_notDoubleWieferich100 p hp_mem) q hq_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
  have hq_sq : 1 < q ^ 2 := by
    have := h.2.1.two_le
    nlinarith
  have hp_sq : 1 < p ^ 2 := by
    have := h.1.two_le
    nlinarith
  have hp_mod : powMod p (q - 1) (q * q) = 1 := by
    rw [powMod_eq, ← sq]
    exact Nat.mod_eq_of_modEq h.2.2.2.1 hq_sq
  have hq_mod : powMod q (p - 1) (p * p) = 1 := by
    rw [powMod_eq, ← sq]
    exact Nat.mod_eq_of_modEq h.2.2.2.2 hp_sq
  rcases hchk with (hle | hne1) | hne2
  · omega
  · exact hne1 hp_mod
  · exact hne2 hq_mod

/-- There is no double Wieferich prime pair `(p, q)` with both primes strictly less than $100$. -/
theorem not_isDoubleWieferichPair_of_lt_100 {p q : ℕ} (hp : p < 100) (hq : q < 100) :
    ¬ IsDoubleWieferichPair p q := by
  intro h
  rcases lt_or_gt_of_ne h.2.2.1 with hpq | hqp
  · exact not_isDoubleWieferichPair_of_lt_100_aux hp hq hpq h
  · exact not_isDoubleWieferichPair_of_lt_100_aux hq hp hqp h.symm

/-- Every Catalan prime-exponent solution with both Cassels divisibilities `(p : ℤ) ∣ y` and
`(q : ℤ) ∣ x` must have at least one exponent $\ge 100$. -/
theorem no_catalan_of_cassels_lt_100 {x y : ℤ} {p q : ℕ}
    (h : IsCatalanPrimeSol x y p q) (hpy : (p : ℤ) ∣ y) (hqx : (q : ℤ) ∣ x)
    (hp : p < 100) (hq : q < 100) : False :=
  not_isDoubleWieferichPair_of_lt_100 hp hq (mihailescu_double_wieferich h hpy hqx)

/-- Unconditional exclusion of positive prime-exponent Catalan solutions $x^p = y^q + 1$ with
odd primes satisfying $p < q < 2p$ and $q < 100$. -/
theorem no_positive_catalan_of_lt_two_mul_lt_100 {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hpq : p < q) (h2p : q < 2 * p) (hq : q < 100) :
    False :=
  not_isDoubleWieferichPair_of_lt_100 (hpq.trans hq) hq
    (mihailescu_double_wieferich_of_lt_two_mul h hpq h2p)

/-! ### 2. Even-Exponent Complete Classification -/

/-- Complete classification of positive prime-exponent Catalan equations $x^p = y^q + 1$ when
an exponent is $2$:
1. $q = 2$ is impossible (Lebesgue's theorem together with $x^2 - y^2 \ne 1$);
2. $(p, q) = (2, 3)$ forces $(x, y) = (3, 2)$ (Euler's theorem);
3. $p = 2$ and $q \ge 5$ forces $2 \mid y$, $q \mid x$, and $q \equiv \pm 1 \pmod 8$
   (Nagell and Ko Chao). -/
theorem catalan_even_exp_classification {p q x y : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hx : 0 < x) (hy : 0 < y) (heq : x ^ p = y ^ q + 1) :
    (q ≠ 2) ∧
    (p = 2 → q = 3 → x = 3 ∧ y = 2) ∧
    (p = 2 → 5 ≤ q → 2 ∣ y ∧ q ∣ x ∧ (q % 8 = 1 ∨ q % 8 = 7)) := by
  have heqZ : (x : ℤ) ^ p - (y : ℤ) ^ q = 1 := by
    have hcast : ((x ^ p : ℕ) : ℤ) = ((y ^ q + 1 : ℕ) : ℤ) := congrArg Nat.cast heq
    push_cast at hcast
    omega
  have hxZ : (x : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hyZ : (y : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    by_cases hp2 : p = 2
    · subst hp2
      exact catalan_ne_of_two_two hyZ heqZ
    · exact lebesgue_catalan hp hp2 hyZ heqZ
  · rintro rfl rfl
    obtain ⟨hx3 | hxneg, hy2⟩ := (euler_catalan hxZ hyZ).mp heqZ
    · exact ⟨by exact_mod_cast hx3, by exact_mod_cast hy2⟩
    · omega
  · rintro rfl hq5
    have hq2 : q ≠ 2 := by omega
    obtain ⟨h2y, hqx⟩ := nagell_two_catalan_dvd hq hq2 hx hy heq
    exact ⟨h2y, hqx, koChao_mod_eight hq hq5 hx hy heq⟩

/-- Unconditional exclusion of $x^2 = y^q + 1$ in positive integers for every prime
$q \ne 3$ with $q \equiv 3, 5 \pmod 8$. -/
theorem catalan_two_prime_excluded_of_mod_eight {q : ℕ}
    (hq : q.Prime) (hq3 : q ≠ 3) (hmod : q % 8 = 3 ∨ q % 8 = 5) :
    ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 = y ^ q + 1 := by
  rintro ⟨x, y, hx, hy, heq⟩
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have h17 := koChao_mod_eight hq hq5 hx hy heq
  omega

/-! ### 3. Full Prime-Exponent Reduction for Catalan's Equation -/

private theorem isPositiveCatalanPrimeSol_toInt {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) : IsCatalanPrimeSol (x : ℤ) (y : ℤ) p q := by
  rcases h with ⟨hp, hq, hp2, hq2, hx, hy, heq⟩
  refine ⟨hp, hq, hp2, hq2, Nat.cast_ne_zero.mpr (by omega),
    Nat.cast_ne_zero.mpr (by omega), ?_⟩
  have hcast : ((x ^ p : ℕ) : ℤ) = ((y ^ q + 1 : ℕ) : ℤ) := congrArg Nat.cast heq
  push_cast at hcast
  omega

private theorem pow_eq_three_of_one_lt {X k : ℕ} (hX : 1 < X) (h : X ^ k = 3) :
    X = 3 ∧ k = 1 := by
  have hk1 : k = 1 := by
    by_contra hne
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at h
    · have hk2 : 2 ≤ k := by omega
      have hge : 4 ≤ X ^ k :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
          _ ≤ X ^ k := Nat.pow_le_pow_left (by omega) k
      omega
  subst hk1
  exact ⟨by simpa using h, rfl⟩

private theorem pow_eq_two_of_one_lt {Y k : ℕ} (hY : 1 < Y) (h : Y ^ k = 2) :
    Y = 2 ∧ k = 1 := by
  have hk1 : k = 1 := by
    by_contra hne
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at h
    · have hk2 : 2 ≤ k := by omega
      have hge : 4 ≤ Y ^ k :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
          _ ≤ Y ^ k := Nat.pow_le_pow_left (by omega) k
      omega
  subst hk1
  exact ⟨by simpa using h, rfl⟩

/-- Full prime-exponent reduction of Catalan's equation $X^m = Y^n + 1$ for $X, Y, m, n > 1$:
either $(X, Y, m, n) = (3, 2, 2, 3)$, or it reduces to Ko Chao's case $x^2 = y^q + 1$ with prime
$q \ge 5$, $q \equiv \pm 1 \pmod 8$, $2 \mid y$, $q \mid x$, or it reduces to a positive odd
prime-exponent solution $x^p = y^q + 1$ satisfying Cassels's minimal-prime divisibility and,
whenever both Cassels divisibilities hold, Mihăilescu's double Wieferich criterion with
$\max(p, q) \ge 100$. -/
theorem catalan_nat_reduction {X Y m n : ℕ}
    (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m) (hn : 1 < n) (heq : X ^ m = Y ^ n + 1) :
    (X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3) ∨
    (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧ q ∣ n ∧
      ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ^ 2 = y ^ q + 1 ∧ 2 ∣ y ∧ q ∣ x) ∨
    (∃ p q x y : ℕ, IsPositiveCatalanPrimeSol x y p q ∧ p ∣ m ∧ q ∣ n ∧
      ((p < q ∧ p ∣ y) ∨ (q < p ∧ q ∣ x)) ∧
      ((p ∣ y ∧ q ∣ x) → IsDoubleWieferichPair p q ∧ 100 ≤ max p q)) := by
  obtain ⟨p, q, x, y, hp, hq, hx, hy, heq', hpm, hqn, hxX, hyY⟩ :=
    exists_prime_exponents_of_catalan_nat hX hY hm hn heq
  obtain ⟨hq2, h23, h25⟩ :=
    catalan_even_exp_classification hp hq (by omega) (by omega) heq'
  by_cases hp2 : p = 2
  · by_cases hq3 : q = 3
    · obtain ⟨hx3, hy2⟩ := h23 hp2 hq3
      subst hp2 hq3
      have hX3 : X ^ (m / 2) = 3 := hxX.symm.trans hx3
      have hY2 : Y ^ (n / 3) = 2 := hyY.symm.trans hy2
      obtain ⟨rfl, hm2⟩ := pow_eq_three_of_one_lt hX hX3
      obtain ⟨rfl, hn3⟩ := pow_eq_two_of_one_lt hY hY2
      have hm_eq : m = 2 := by
        have := Nat.div_mul_cancel hpm
        omega
      have hn_eq : n = 3 := by
        have := Nat.div_mul_cancel hqn
        omega
      exact Or.inl ⟨rfl, rfl, hm_eq, hn_eq⟩
    · have hq5 : 5 ≤ q := by
        have hq4 : q ≠ 4 := fun h4 ↦ by
          subst h4
          exact absurd hq (by norm_num)
        have := hq.two_le
        omega
      obtain ⟨h2y, hqx, hmod⟩ := h25 hp2 hq5
      subst hp2
      exact Or.inr (Or.inl ⟨q, hq, hq5, hmod, hqn, x, y, hx, hy, heq', h2y, hqx⟩)
  · have hsol : IsPositiveCatalanPrimeSol x y p q :=
      ⟨hp, hq, hp2, hq2, by omega, by omega, heq'⟩
    have hsolZ : IsCatalanPrimeSol (x : ℤ) (y : ℤ) p q := isPositiveCatalanPrimeSol_toInt hsol
    have hcass : (p < q ∧ p ∣ y) ∨ (q < p ∧ q ∣ x) := by
      rcases lt_or_gt_of_ne hsolZ.ne_exp with hpq | hqp
      · exact Or.inl ⟨hpq, cassels_dvd_y_of_lt hsol hpq⟩
      · exact Or.inr ⟨hqp, cassels_dvd_x_of_gt hsol hqp⟩
    have hdw_imp : (p ∣ y ∧ q ∣ x) → IsDoubleWieferichPair p q ∧ 100 ≤ max p q := by
      rintro ⟨hpy, hqx⟩
      have hdw : IsDoubleWieferichPair p q :=
        mihailescu_double_wieferich hsolZ (Int.natCast_dvd_natCast.mpr hpy)
          (Int.natCast_dvd_natCast.mpr hqx)
      have hge : 100 ≤ max p q := by
        by_contra hlt
        exact not_isDoubleWieferichPair_of_lt_100 (by omega) (by omega) hdw
      exact ⟨hdw, hge⟩
    exact Or.inr (Or.inr ⟨p, q, x, y, hsol, hpm, hqn, hcass, hdw_imp⟩)

/-! ### 4. Combined Cyclotomic, Double Wieferich, and Real Selmer Obstruction Package -/

/-- Combined obstruction package for a positive prime-exponent Catalan solution $x^p = y^q + 1$
satisfying both Cassels divisibilities $p \mid y$ and $q \mid x$: Mihăilescu's double Wieferich
criterion, square divisibilities $q^2 \mid x$ and $p^2 \mid y$, small-prime lower bound
$\max(p, q) \ge 100$, Cassels size bounds, and non-divisibility of the real cyclotomic degree
$[\mathbb{Q}(\zeta_p)^+ : \mathbb{Q}]$ by $q$ whenever $p \not\equiv 1 \pmod q$. -/
theorem catalan_prime_obstruction_package {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hpy : p ∣ y) (hqx : q ∣ x) :
    have : Fact p.Prime := ⟨h.1⟩
    IsDoubleWieferichPair p q ∧ q ^ 2 ∣ x ∧ p ^ 2 ∣ y ∧ 100 ≤ max p q ∧
      p ^ (q - 1) + 1 ≤ x ∧ q ^ (p - 1) - 1 ≤ y ∧
      (¬ p ≡ 1 [MOD q] →
        ¬ q ∣ Module.finrank ℚ (maximalRealSubfield (CyclotomicField p ℚ))) := by
  have : Fact p.Prime := ⟨h.1⟩
  have hZ : IsCatalanPrimeSol (x : ℤ) (y : ℤ) p q := isPositiveCatalanPrimeSol_toInt h
  have hpyZ : (p : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr hpy
  have hqxZ : (q : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr hqx
  have hdw : IsDoubleWieferichPair p q := mihailescu_double_wieferich hZ hpyZ hqxZ
  obtain ⟨hq2Z, hp2Z⟩ := catalan_sq_dvd_of_cassels hZ hpyZ hqxZ
  have hq2 : q ^ 2 ∣ x := by exact_mod_cast hq2Z
  have hp2 : p ^ 2 ∣ y := by exact_mod_cast hp2Z
  have hge100 : 100 ≤ max p q := by
    by_contra hlt
    exact not_isDoubleWieferichPair_of_lt_100 (by omega) (by omega) hdw
  obtain ⟨hx_lb, hy_lb, _, _⟩ := cassels_lower_bounds h hpy hqx
  have hp3 : 3 ≤ p := by
    have := h.1.two_le
    have := h.2.2.1
    omega
  refine ⟨hdw, hq2, hp2, hge100, hx_lb, hy_lb, fun hmod ↦ ?_⟩
  exact not_dvd_finrank_realCyclotomicField_of_not_modEq hp3 hmod

/-- Real cyclotomic Selmer and double Wieferich synthesis in the non-splitting regime
$p \not\equiv 1 \pmod q$: combines Mihăilescu's double Wieferich criterion and $\max(p, q) \ge 100$
with the cardinality of the real unit quotient $E^+ / (E^+)^q$, non-divisibility of
$[\mathbb{Q}(\zeta_p)^+ : \mathbb{Q}]$ by $q$, and invertibility of
$|\mathrm{Gal}(\mathbb{Q}(\zeta_p)^+ / \mathbb{Q})|$ in $\mathbb{Z}/q\mathbb{Z}$. -/
theorem catalan_realCyclotomic_selmer_synthesis {x y p q : ℕ}
    (h : IsPositiveCatalanPrimeSol x y p q) (hpy : p ∣ y) (hqx : q ∣ x)
    (hmod : ¬ p ≡ 1 [MOD q]) :
    have : Fact p.Prime := ⟨h.1⟩
    have : Fact q.Prime := ⟨h.2.1⟩
    IsDoubleWieferichPair p q ∧
      100 ≤ max p q ∧
      Nat.card ((𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ ⧸
        (powMonoidHom (α := (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))ˣ) q).range) =
        q ^ ((p - 1) / 2 - 1) ∧
      ¬ q ∣ Module.finrank ℚ (maximalRealSubfield (CyclotomicField p ℚ)) ∧
      IsUnit (Nat.card (Gal(maximalRealSubfield (CyclotomicField p ℚ)/ℚ)) : ZMod q) := by
  have : Fact p.Prime := ⟨h.1⟩
  have : Fact q.Prime := ⟨h.2.1⟩
  obtain ⟨hdw, _, _, hge100, _, _, hndvd⟩ := catalan_prime_obstruction_package h hpy hqx
  have hp3 : 3 ≤ p := by
    have := h.1.two_le
    have := h.2.2.1
    omega
  have hq3 : 3 ≤ q := by
    have := h.2.1.two_le
    have := h.2.2.2.1
    omega
  exact ⟨hdw, hge100, real_unit_q_quotient_card hp3 hq3, hndvd hmod,
    isUnit_card_gal_realCyclotomicField_zmod hp3 hmod⟩

/-! ### 5. Non-Degenerate and Sharpness Witnesses -/

/-- Non-degenerate witness inhabiting the exceptional branch $(X, Y, m, n) = (3, 2, 2, 3)$ of
`catalan_nat_reduction`. -/
theorem catalan_nat_reduction_witness_three_two :
    1 < 3 ∧ 1 < 2 ∧ 1 < 2 ∧ 1 < 3 ∧ 3 ^ 2 = 2 ^ 3 + 1 := by
  decide

/-- Concrete unconditional exclusion of $x^2 = y^5 + 1$ in positive integers via Ko Chao's
mod-$8$ criterion. -/
theorem catalan_two_five_impossible :
    ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 = y ^ 5 + 1 :=
  catalan_two_prime_excluded_of_mod_eight (by norm_num) (by decide) (Or.inr (by decide))

/-- Concrete unconditional exclusion of $x^5 = y^7 + 1$ in positive integers via Mihăilescu's
double Wieferich criterion and small-prime exclusion. -/
theorem catalan_five_seven_impossible :
    ¬ ∃ x y : ℕ, IsPositiveCatalanPrimeSol x y 5 7 := by
  rintro ⟨x, y, h⟩
  exact no_positive_catalan_of_lt_two_mul_lt_100 h (by omega) (by omega) (by omega)

/-- Sharpness and non-vacuity of the small-prime bound $\max(p, q) \ge 100$ for double Wieferich
pairs, witnessed by the concrete pair $(83, 4871)$. -/
theorem exists_doubleWieferichPair_ge_100 :
    ∃ p q : ℕ, IsDoubleWieferichPair p q ∧ 100 ≤ max p q :=
  ⟨83, 4871, isDoubleWieferichPair_83_4871, by decide⟩

end CatalanFoundation
