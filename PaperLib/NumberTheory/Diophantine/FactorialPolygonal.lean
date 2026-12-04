module

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.AbcConjecture

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factorial–Polygonal Diophantine Equations, Legendre Obstructions, and Conditional Finiteness

This module develops reusable arithmetic infrastructure for Diophantine equations relating
factorials and polygonal numbers:

1. **Factorial radical and Erdős's primorial bound**: the prime factors of $n!$ are precisely the
   primes $p \le n$ (`Nat.primeFactors_factorial`), so the radical of $n!$ equals the primorial
   $n\#$ (`Nat.radical_factorial_eq_primorial`) and satisfies $\mathrm{rad}(n!) \le 4^n$
   (`Nat.radical_factorial_le_four_pow`), together with submultiplicativity and divisibility
   monotonicity of `UniqueFactorizationMonoid.radical` on $\mathbb{N}$ (`Nat.radical_mul_le`,
   `Nat.radical_le_of_dvd`).
2. **Non-squareness of factorials**: by Bertrand's postulate, for every $n \ge 2$ there exists a
   prime $p \in (n/2, n]$ dividing $n!$ to the exact first power, whence $n!$ is never a square
   (`Nat.not_isSquare_factorial`, `Nat.factorial_eq_sq_iff`, `Int.factorial_eq_sq_iff`).
3. **Polygonal square completion and Legendre obstructions**: completing the square yields
   $8(k - 2) p_k(x) + (k - 4)^2 = (2(k - 2)x - (k - 4))^2$
   (`Nat.eight_mul_sub_two_mul_genPolygonal_add_sq`), characterizing generalized $k$-gonal numbers
   (`Nat.eq_genPolygonal_iff_sq_eq`, `Nat.eq_genPolygonal_iff_exists_sq`) and supplying a
   quadratic-nonresidue obstruction via the Legendre symbol
   (`Nat.ne_genPolygonal_of_legendreSym_eq_neg_one`,
   `Nat.ne_polygonalNumber_of_legendreSym_eq_neg_one`).
4. **Conditional finiteness under the $abc$ conjecture**: assuming `TauCeti.AbcConjecture`, for
   every $k \ge 3$ the equations $n! = p_k(x)$ over $\mathbb{N} \times \mathbb{Z}$ and over
   $\mathbb{N} \times \mathbb{N}$ admit only finitely many solutions
   (`Nat.finite_factorial_eq_genPolygonal_of_abcConjecture`,
   `Nat.finite_factorial_eq_polygonalNumber_of_abcConjecture`).

## Main declarations

- `Nat.primeFactors_factorial`, `Nat.radical_factorial_eq_primorial`,
  `Nat.radical_factorial_le_four_pow`, `Nat.radical_mul_le`, `Nat.radical_le_of_dvd`:
  factorial prime factors, radical-primorial identity, Erdős's bound $\mathrm{rad}(n!) \le 4^n$,
  and basic radical inequalities on $\mathbb{N}$.
- `Nat.not_isSquare_factorial`, `Nat.factorial_eq_sq_iff`, `Int.factorial_eq_sq_iff`:
  classification of square factorials via Bertrand's postulate.
- `Nat.eight_mul_sub_two_mul_genPolygonal_add_sq`, `Nat.eq_genPolygonal_iff_sq_eq`,
  `Nat.eq_genPolygonal_iff_exists_sq`, `Nat.ne_genPolygonal_of_legendreSym_eq_neg_one`,
  `Nat.ne_polygonalNumber_of_legendreSym_eq_neg_one`:
  completing-the-square identities and Legendre-symbol obstructions for polygonal numbers.
- `Nat.finite_factorial_eq_genPolygonal_of_abcConjecture`,
  `Nat.finite_factorial_eq_polygonalNumber_of_abcConjecture`:
  conditional finiteness of $n! = p_k(x)$ for every fixed $k \ge 3$ under `TauCeti.AbcConjecture`.
-/

public section

open UniqueFactorizationMonoid PaperLib.Nat

namespace Nat

/-! ### Factorial radical and Erdős's primorial bound -/

/-- The prime factors of $n!$ are precisely the primes $p \le n$. -/
theorem primeFactors_factorial (n : ℕ) : n.factorial.primeFactors = n.primesLE := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, Nat.factorial_ne_zero, not_false_eq_true, and_true,
    Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff]
  exact ⟨fun ⟨hp, hdvd⟩ ↦ ⟨hp.dvd_factorial.mp hdvd, hp⟩,
    fun ⟨hle, hp⟩ ↦ ⟨hp, hp.dvd_factorial.mpr hle⟩⟩

/-- The radical of $n!$ equals the primorial $n\#$. -/
theorem radical_factorial_eq_primorial (n : ℕ) :
    radical n.factorial = primorial n := by
  rw [Nat.radical_eq_prod_primeFactors, primeFactors_factorial, primorial_eq_prod_primesLE]

/-- Erdős's exponential bound on the radical of a factorial: $\mathrm{rad}(n!) \le 4^n$. -/
theorem radical_factorial_le_four_pow (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  rw [radical_factorial_eq_primorial]
  exact primorial_le_four_pow n

/-- Submultiplicativity of the radical on $\mathbb{N}$:
$\mathrm{rad}(ab) \le \mathrm{rad}(a)\,\mathrm{rad}(b)$. -/
theorem radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b :=
  Nat.le_of_dvd (mul_pos (Nat.radical_pos a) (Nat.radical_pos b)) radical_mul_dvd

/-- Divisibility monotonicity of the radical on $\mathbb{N}$: if $a \mid b$ with $b \neq 0$, then
$\mathrm{rad}(a) \le \mathrm{rad}(b)$. -/
theorem radical_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) : radical a ≤ radical b :=
  Nat.le_of_dvd (Nat.radical_pos b) (radical_dvd_radical hab hb)

/-! ### Factorials are never squares for $n \ge 2$ -/

private lemma not_sq_dvd_factorial_of_lt_two_mul {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, k < 2 * p → ¬ p ^ 2 ∣ k.factorial
  | 0, _, h => by
    have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd (by decide) h
    have hp2 : 2 ≤ p := hp.two_le
    rw [sq] at hle
    nlinarith
  | k + 1, hk, h => by
    rw [Nat.factorial_succ] at h
    by_cases hpk : p ∣ k + 1
    · have hkeq : k + 1 = p := by
        rcases hpk with ⟨q, hq⟩
        have hq0 : 1 ≤ q := by
          rcases eq_or_ne q 0 with rfl | hq'
          · simp at hq
          · omega
        have hq1 : q = 1 := by nlinarith
        rw [hq, hq1, mul_one]
      rw [hkeq, sq] at h
      have hdvd : p ∣ k.factorial := (mul_dvd_mul_iff_left hp.ne_zero).mp h
      have hple : p ≤ k := hp.dvd_factorial.mp hdvd
      omega
    · have hcop : Nat.Coprime (p ^ 2) (k + 1) := (hp.coprime_iff_not_dvd.mpr hpk).pow_left 2
      exact not_sq_dvd_factorial_of_lt_two_mul hp k (by omega) (hcop.dvd_of_dvd_mul_left h)

/-- For every $n \ge 2$, the factorial $n!$ is not a perfect square. -/
theorem not_isSquare_factorial {n : ℕ} (hn : 2 ≤ n) : ¬ IsSquare n.factorial := by
  rintro ⟨x, hx⟩
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hple : p ≤ n := by omega
  have hnlt : n < 2 * p := by omega
  have hpdvd : p ∣ x * x := hx ▸ hp.dvd_factorial.mpr hple
  have hpx : p ∣ x := (hp.dvd_mul.mp hpdvd).elim id id
  have hp2 : p ^ 2 ∣ n.factorial := by
    rw [hx, sq]
    exact mul_dvd_mul hpx hpx
  exact not_sq_dvd_factorial_of_lt_two_mul hp n hnlt hp2

/-- Classification of natural-number solutions to $n! = x^2$: the only solutions are
$(n, x) \in \{(0, 1), (1, 1)\}$. -/
theorem factorial_eq_sq_iff {n x : ℕ} :
    n.factorial = x ^ 2 ↔ (n = 0 ∧ x = 1) ∨ (n = 1 ∧ x = 1) := by
  constructor
  · intro h
    by_cases hn : 2 ≤ n
    · exact absurd ⟨x, by simpa [sq] using h⟩ (not_isSquare_factorial hn)
    · interval_cases n
      · rw [Nat.factorial_zero, sq] at h
        exact Or.inl ⟨rfl, by nlinarith⟩
      · rw [Nat.factorial_one, sq] at h
        exact Or.inr ⟨rfl, by nlinarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-! ### Polygonal square completion and Legendre-symbol obstructions -/

/-- Completing the square for generalized $k$-gonal numbers:
$8(k - 2) p_k(x) + (k - 4)^2 = (2(k - 2)x - (k - 4))^2$. -/
theorem eight_mul_sub_two_mul_genPolygonal_add_sq (k : ℕ) (x : ℤ) :
    8 * ((k : ℤ) - 2) * genPolygonal k x + ((k : ℤ) - 4) ^ 2 =
      (2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4)) ^ 2 := by
  have h2 := two_mul_genPolygonal k x
  linear_combination 4 * ((k : ℤ) - 2) * h2

/-- Pointwise square-completion equivalence for $k \ge 3$: $m = p_k(x)$ if and only if
$8(k - 2)m + (k - 4)^2 = (2(k - 2)x - (k - 4))^2$. -/
theorem eq_genPolygonal_iff_sq_eq {k : ℕ} (hk : 3 ≤ k) {m x : ℤ} :
    m = genPolygonal k x ↔
      8 * ((k : ℤ) - 2) * m + ((k : ℤ) - 4) ^ 2 =
        (2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4)) ^ 2 := by
  constructor
  · rintro rfl
    exact eight_mul_sub_two_mul_genPolygonal_add_sq k x
  · intro h
    have hsq := eight_mul_sub_two_mul_genPolygonal_add_sq k x
    have hk0 : 8 * ((k : ℤ) - 2) ≠ 0 := by omega
    exact mul_left_cancel₀ hk0 (by linarith)

/-- Existence characterization of generalized $k$-gonal numbers for $k \ge 3$: $m$ is a
generalized $k$-gonal number if and only if $8(k - 2)m + (k - 4)^2 = y^2$ for some
$y \in \mathbb{Z}$ satisfying $2(k - 2) \mid y + (k - 4)$. -/
theorem eq_genPolygonal_iff_exists_sq {k : ℕ} (hk : 3 ≤ k) {m : ℤ} :
    (∃ x : ℤ, m = genPolygonal k x) ↔
      ∃ y : ℤ, 8 * ((k : ℤ) - 2) * m + ((k : ℤ) - 4) ^ 2 = y ^ 2 ∧
        2 * ((k : ℤ) - 2) ∣ y + ((k : ℤ) - 4) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4),
      eight_mul_sub_two_mul_genPolygonal_add_sq k x, ⟨x, by ring⟩⟩
  · rintro ⟨y, hy, ⟨x, hx⟩⟩
    refine ⟨x, (eq_genPolygonal_iff_sq_eq hk).mpr ?_⟩
    have hyx : y = 2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4) := by linarith
    rw [← hyx]
    exact hy

/-- Legendre-symbol obstruction for generalized $k$-gonal numbers: if
$\left(\frac{8(k - 2)m + (k - 4)^2}{p}\right) = -1$ for a prime $p$, then $m \neq p_k(x)$ for
every $x \in \mathbb{Z}$. -/
theorem ne_genPolygonal_of_legendreSym_eq_neg_one {k : ℕ} {m x : ℤ} {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (8 * ((k : ℤ) - 2) * m + ((k : ℤ) - 4) ^ 2) = -1) :
    m ≠ genPolygonal k x := by
  rintro rfl
  rw [eight_mul_sub_two_mul_genPolygonal_add_sq, legendreSym.eq_neg_one_iff] at hleg
  exact hleg ⟨(2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4) : ZMod p), by push_cast; ring⟩

/-- Legendre-symbol obstruction for ordinary $k$-gonal numbers with $k \ge 2$: if
$\left(\frac{8(k - 2)m + (k - 4)^2}{p}\right) = -1$ for a prime $p$, then $m \neq p_k(x)$ for
every $x \in \mathbb{N}$. -/
theorem ne_polygonalNumber_of_legendreSym_eq_neg_one {k : ℕ} (hk : 2 ≤ k) {m x : ℕ} {p : ℕ}
    [Fact p.Prime]
    (hleg : legendreSym p (8 * ((k : ℤ) - 2) * (m : ℤ) + ((k : ℤ) - 4) ^ 2) = -1) :
    m ≠ polygonalNumber k x := by
  intro hm
  have hZ : (m : ℤ) = genPolygonal k x := by rw [hm, coe_polygonalNumber hk]
  exact ne_genPolygonal_of_legendreSym_eq_neg_one hleg hZ

/-! ### Conditional finiteness of $n! = p_k(x)$ under the $abc$ conjecture -/

private lemma pow_le_factorial_add (Q : ℕ) : ∀ r : ℕ, Q ^ r ≤ (Q + r).factorial
  | 0 => by simpa using Nat.succ_le_of_lt (Nat.factorial_pos Q)
  | r + 1 => by
    rw [pow_succ', ← add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (pow_le_factorial_add Q r)

private lemma exists_lt_of_factorial_le_mul_pow (B C : ℕ) (hC : 1 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, n.factorial ≤ B * C ^ n → n < N := by
  refine ⟨2 * C + B * C ^ (2 * C), fun n h ↦ ?_⟩
  by_contra hge
  push Not at hge
  set Q := 2 * C
  set r₀ := B * C ^ Q
  set r := n - Q
  have hr_ge : r₀ ≤ r := by omega
  have hn_eq : Q + r = n := by omega
  have hlt1 : r₀ < 2 ^ r :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hr_ge)
  have hCpos : 0 < C ^ r := pow_pos (by omega) r
  have hlt2 : B * C ^ n < Q ^ r := by
    calc
      B * C ^ n = B * C ^ (Q + r) := by rw [hn_eq]
      _ = r₀ * C ^ r := by rw [pow_add]; ring
      _ < 2 ^ r * C ^ r := Nat.mul_lt_mul_of_pos_right hlt1 hCpos
      _ = Q ^ r := by rw [← mul_pow]
  have hfac : Q ^ r ≤ n.factorial := hn_eq ▸ pow_le_factorial_add Q r
  omega

private lemma abc_factorial_sq_bound {a₀ b₀ n y : ℕ} {K' : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hK' : 1 ≤ K')
    (hK : ∀ A B C : ℕ, 0 < A → 0 < B → A.Coprime B → A + B = C →
      (C : ℝ) ≤ K' * ((radical (A * B * C) : ℕ) : ℝ) ^ ((6 : ℝ) / 5))
    (hy_sq : a₀ * n.factorial + b₀ = y ^ 2) :
    (y : ℝ) ^ 4 ≤
      ((b₀ : ℝ) * K' * ((a₀ * b₀ : ℕ) : ℝ) ^ ((6 : ℝ) / 5)) ^ 5 * (4096 : ℝ) ^ n := by
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0] at hy_sq; omega
  set M₀ : ℕ := a₀ * b₀
  have hM₀_pos : 0 < M₀ := mul_pos ha₀ hb₀
  set L : ℝ := (b₀ : ℝ) * K' * (M₀ : ℝ) ^ ((6 : ℝ) / 5)
  set g := Nat.gcd (a₀ * n.factorial) b₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hb₀
  have hg_dvd_a : g ∣ a₀ * n.factorial := Nat.gcd_dvd_left _ _
  have hg_dvd_b : g ∣ b₀ := Nat.gcd_dvd_right _ _
  have hg_le : g ≤ b₀ := Nat.le_of_dvd hb₀ hg_dvd_b
  have hg_dvd_c : g ∣ y ^ 2 := hy_sq ▸ dvd_add hg_dvd_a hg_dvd_b
  set A := a₀ * n.factorial / g
  set B := b₀ / g
  set C := y ^ 2 / g
  have hA_pos : 0 < A :=
    Nat.div_pos (Nat.le_of_dvd (mul_pos ha₀ (Nat.factorial_pos n)) hg_dvd_a) hg_pos
  have hB_pos : 0 < B := Nat.div_pos hg_le hg_pos
  have hcop : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg_pos
  have hABC : A + B = C := by
    have hmul : g * (A + B) = g * C := by
      rw [mul_add, Nat.mul_div_cancel' hg_dvd_a, Nat.mul_div_cancel' hg_dvd_b,
        Nat.mul_div_cancel' hg_dvd_c, hy_sq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have habc_ineq : (C : ℝ) ≤ K' * ((radical (A * B * C) : ℕ) : ℝ) ^ ((6 : ℝ) / 5) :=
    hK A B C hA_pos hB_pos hcop hABC
  have hrad_le : radical (A * B * C) ≤ M₀ * 4 ^ n * y := by
    have hdvd_prod : A * B * C ∣ (a₀ * n.factorial) * b₀ * y ^ 2 :=
      mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hg_dvd_a) (Nat.div_dvd_of_dvd hg_dvd_b))
        (Nat.div_dvd_of_dvd hg_dvd_c)
    have hrhs_ne : (a₀ * n.factorial) * b₀ * y ^ 2 ≠ 0 := by positivity
    calc
      radical (A * B * C) ≤ radical ((a₀ * n.factorial) * b₀ * y ^ 2) :=
        radical_le_of_dvd hdvd_prod hrhs_ne
      _ = radical (M₀ * n.factorial * y ^ 2) := by congr 1; ring
      _ ≤ radical (M₀ * n.factorial) * radical (y ^ 2) := radical_mul_le _ _
      _ ≤ (radical M₀ * radical n.factorial) * radical (y ^ 2) :=
        Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ = radical M₀ * radical n.factorial * radical y := by rw [radical_pow y two_ne_zero]
      _ ≤ M₀ * 4 ^ n * y := by
        have h1 : radical M₀ ≤ M₀ := Nat.radical_le_self_iff.mpr hM₀_pos.ne'
        have h2 : radical n.factorial ≤ 4 ^ n := radical_factorial_le_four_pow n
        have h3 : radical y ≤ y := Nat.radical_le_self_iff.mpr hy_pos.ne'
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hy2_le : (y : ℝ) ^ 2 ≤ (b₀ : ℝ) * (C : ℝ) := by
    have h1 : y ^ 2 = g * C := (Nat.mul_div_cancel' hg_dvd_c).symm
    have h2 : y ^ 2 ≤ b₀ * C := h1 ▸ Nat.mul_le_mul_right C hg_le
    exact_mod_cast h2
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one hK'
  have hy_posR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
  have hy_rpow_le : (y : ℝ) ^ ((4 : ℝ) / 5) ≤ L * ((4 : ℝ) ^ n) ^ ((6 : ℝ) / 5) := by
    have hstep1 : (y : ℝ) ^ 2 ≤
        (b₀ : ℝ) * K' * ((M₀ : ℝ) * (4 : ℝ) ^ n * (y : ℝ)) ^ ((6 : ℝ) / 5) := by
      have hradR : ((radical (A * B * C) : ℕ) : ℝ) ≤ (M₀ : ℝ) * (4 : ℝ) ^ n * (y : ℝ) := by
        exact_mod_cast hrad_le
      calc
        (y : ℝ) ^ 2 ≤ (b₀ : ℝ) * (C : ℝ) := hy2_le
        _ ≤ (b₀ : ℝ) * (K' * ((radical (A * B * C) : ℕ) : ℝ) ^ ((6 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left habc_ineq (Nat.cast_nonneg b₀)
        _ ≤ (b₀ : ℝ) * (K' * ((M₀ : ℝ) * (4 : ℝ) ^ n * (y : ℝ)) ^ ((6 : ℝ) / 5)) := by gcongr
        _ = (b₀ : ℝ) * K' * ((M₀ : ℝ) * (4 : ℝ) ^ n * (y : ℝ)) ^ ((6 : ℝ) / 5) := by ring
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at hstep1
    have hsplit : (y : ℝ) ^ 2 = (y : ℝ) ^ ((4 : ℝ) / 5) * (y : ℝ) ^ ((6 : ℝ) / 5) := by
      rw [← Real.rpow_add hy_posR]; norm_num
    have hstep2 : (y : ℝ) ^ ((4 : ℝ) / 5) * (y : ℝ) ^ ((6 : ℝ) / 5) ≤
        (L * ((4 : ℝ) ^ n) ^ ((6 : ℝ) / 5)) * (y : ℝ) ^ ((6 : ℝ) / 5) := by
      rw [← hsplit]
      calc
        (y : ℝ) ^ 2 ≤ (b₀ : ℝ) * K' *
            (((M₀ : ℝ) ^ ((6 : ℝ) / 5) * ((4 : ℝ) ^ n) ^ ((6 : ℝ) / 5)) *
              (y : ℝ) ^ ((6 : ℝ) / 5)) := hstep1
        _ = (L * ((4 : ℝ) ^ n) ^ ((6 : ℝ) / 5)) * (y : ℝ) ^ ((6 : ℝ) / 5) := by
          simp only [L]; ring
    exact le_of_mul_le_mul_right hstep2 (Real.rpow_pos_of_pos hy_posR _)
  have hpow5 := pow_le_pow_left₀ (by positivity) hy_rpow_le 5
  rw [mul_pow] at hpow5
  have hlhs : ((y : ℝ) ^ ((4 : ℝ) / 5)) ^ 5 = (y : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg y)]; norm_num
  have hrhs : (((4 : ℝ) ^ n) ^ ((6 : ℝ) / 5)) ^ 5 = (4096 : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h6 : (6 : ℝ) / 5 * (5 : ℕ) = (6 : ℕ) := by norm_num
    rw [h6, Real.rpow_natCast, ← pow_mul, mul_comm n 6, pow_mul]; norm_num
  rwa [hlhs, hrhs] at hpow5

/-- **Conditional finiteness of $n! = p_k(x)$ over $\mathbb{N} \times \mathbb{Z}$ under the $abc$
conjecture**: assuming `TauCeti.AbcConjecture`, for every $k \ge 3$ there are only finitely many
pairs $(n, x) \in \mathbb{N} \times \mathbb{Z}$ satisfying $n! = p_k(x)$. -/
theorem finite_factorial_eq_genPolygonal_of_abcConjecture (h_abc : TauCeti.AbcConjecture)
    {k : ℕ} (hk : 3 ≤ k) :
    {p : ℕ × ℤ | (p.1.factorial : ℤ) = genPolygonal k p.2}.Finite := by
  by_cases hk4 : k = 4
  · subst hk4
    refine (({(0, 1), (0, -1), (1, 1), (1, -1)} : Set (ℕ × ℤ)).toFinite).subset ?_
    rintro ⟨n, x⟩ h
    simp only [Set.mem_ofPred_eq, genPolygonal_four_eq] at h
    have hx_nat : n.factorial = x.natAbs ^ 2 := by
      have hZ : (n.factorial : ℤ) = (x.natAbs : ℤ) ^ 2 := by rw [h, Int.natAbs_sq]
      exact_mod_cast hZ
    rcases factorial_eq_sq_iff.mp hx_nat with ⟨rfl, hx1⟩ | ⟨rfl, hx1⟩
    · rcases Int.natAbs_eq_iff.mp hx1 with rfl | rfl <;> simp
    · rcases Int.natAbs_eq_iff.mp hx1 with rfl | rfl <;> simp
  · set a₀ : ℕ := 8 * (k - 2)
    set b₀ : ℕ := ((k : ℤ) - 4).natAbs ^ 2
    have ha₀_pos : 0 < a₀ := by omega
    have hb₀_pos : 0 < b₀ := by
      have hne : ((k : ℤ) - 4).natAbs ≠ 0 := by omega
      positivity
    have ha₀Z : (a₀ : ℤ) = 8 * ((k : ℤ) - 2) := by
      simp only [a₀]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
    have hb₀Z : (b₀ : ℤ) = ((k : ℤ) - 4) ^ 2 := by
      simp only [b₀, Nat.cast_pow, Int.natAbs_sq]
    obtain ⟨K, hK⟩ := (TauCeti.abcConjecture_iff_nat.mp h_abc) (1 / 5) (by norm_num)
    set K' : ℝ := max K 1
    have hK' : ∀ A B C : ℕ, 0 < A → 0 < B → A.Coprime B → A + B = C →
        (C : ℝ) ≤ K' * ((radical (A * B * C) : ℕ) : ℝ) ^ ((6 : ℝ) / 5) := fun A B C hA hB hc hS ↦ by
      have h1 := hK A B C hA hB hc hS
      have hexp : (1 : ℝ) + 1 / 5 = 6 / 5 := by norm_num
      rw [hexp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity))
    set L : ℝ := (b₀ : ℝ) * K' * ((a₀ * b₀ : ℕ) : ℝ) ^ ((6 : ℝ) / 5)
    set B₁ : ℕ := Nat.ceil (L ^ 5) + 1
    obtain ⟨N₀, hN₀⟩ := exists_lt_of_factorial_le_mul_pow B₁ 4096 (by decide)
    set Y₀ : ℤ := ((a₀ * N₀.factorial + b₀ : ℕ) : ℤ)
    refine ((Set.finite_Iio N₀).prod (Set.finite_Icc (-(Y₀ + (k : ℤ))) (Y₀ + (k : ℤ)))).subset ?_
    rintro ⟨n, x⟩ hx
    simp only [Set.mem_ofPred_eq] at hx
    set yZ : ℤ := 2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4)
    set y : ℕ := yZ.natAbs
    have hy_sqZ : (a₀ : ℤ) * (n.factorial : ℤ) + (b₀ : ℤ) = (y : ℤ) ^ 2 := by
      rw [ha₀Z, hb₀Z, hx, eight_mul_sub_two_mul_genPolygonal_add_sq, Int.natAbs_sq]
    have hy_sq : a₀ * n.factorial + b₀ = y ^ 2 := by exact_mod_cast hy_sqZ
    have hy_pos : 0 < y := by
      by_contra h0
      have hy0 : y = 0 := by omega
      rw [hy0] at hy_sq; omega
    have hy4_le : (y : ℝ) ^ 4 ≤ L ^ 5 * (4096 : ℝ) ^ n :=
      abc_factorial_sq_bound ha₀_pos hb₀_pos (le_max_right K 1) hK' hy_sq
    have hfac_le : n.factorial ≤ B₁ * 4096 ^ n := by
      have h1 : (n.factorial : ℝ) ≤ (y : ℝ) ^ 4 := by
        have hny : n.factorial ≤ y ^ 2 := by nlinarith
        have hny2 : n.factorial ≤ y ^ 4 :=
          hny.trans (by nlinarith [Nat.one_le_pow 2 y hy_pos])
        exact_mod_cast hny2
      have h2 : (n.factorial : ℝ) ≤ (B₁ : ℝ) * (4096 : ℝ) ^ n := by
        have hLB : L ^ 5 ≤ (B₁ : ℝ) := by
          have := Nat.le_ceil (L ^ 5)
          simp only [B₁, Nat.cast_add, Nat.cast_one]
          linarith
        exact h1.trans (hy4_le.trans (mul_le_mul_of_nonneg_right hLB (by positivity)))
      exact_mod_cast h2
    have hn_lt : n < N₀ := hN₀ n hfac_le
    have hy_le_Y₀ : (y : ℤ) ≤ Y₀ := by
      have h1 : y ≤ y ^ 2 := by rw [sq]; exact Nat.le_mul_self y
      have h2 : y ^ 2 ≤ a₀ * N₀.factorial + b₀ := by
        rw [← hy_sq]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left a₀ (Nat.factorial_le hn_lt.le)) b₀
      exact Int.ofNat_le.mpr (h1.trans h2)
    have hx_bounds : -(Y₀ + (k : ℤ)) ≤ x ∧ x ≤ Y₀ + (k : ℤ) := by
      have habs : |2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4)| = (y : ℤ) := by
        simp only [y, yZ, Int.natCast_natAbs]
      have hlow : -Y₀ ≤ 2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4) := by
        have := neg_abs_le (2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4))
        linarith
      have hhigh : 2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4) ≤ Y₀ := by
        have := le_abs_self (2 * ((k : ℤ) - 2) * x - ((k : ℤ) - 4))
        linarith
      have hk2 : (2 : ℤ) ≤ 2 * ((k : ℤ) - 2) := by omega
      constructor <;> nlinarith
    exact ⟨hn_lt, hx_bounds⟩

/-- **Conditional finiteness of $n! = p_k(x)$ over $\mathbb{N} \times \mathbb{N}$ under the $abc$
conjecture**: assuming `TauCeti.AbcConjecture`, for every $k \ge 3$ there are only finitely many
pairs $(n, x) \in \mathbb{N} \times \mathbb{N}$ satisfying $n! = p_k(x)$. -/
theorem finite_factorial_eq_polygonalNumber_of_abcConjecture (h_abc : TauCeti.AbcConjecture)
    {k : ℕ} (hk : 3 ≤ k) :
    {p : ℕ × ℕ | p.1.factorial = polygonalNumber k p.2}.Finite := by
  have hfin := finite_factorial_eq_genPolygonal_of_abcConjecture h_abc hk
  let f : ℕ × ℕ → ℕ × ℤ := fun p ↦ (p.1, (p.2 : ℤ))
  have hinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    simp only [f, Prod.mk.injEq, Int.natCast_inj] at h
    exact Prod.ext h.1 h.2
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro ⟨n, x⟩ h
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, f] at h ⊢
  rw [← coe_polygonalNumber (by omega : 2 ≤ k), h]

end Nat

namespace Int

/-- Classification of integer solutions to $n! = x^2$: the only solutions are
$n \in \{0, 1\}$ and $|x| = 1$. -/
theorem factorial_eq_sq_iff {n : ℕ} {x : ℤ} :
    (n.factorial : ℤ) = x ^ 2 ↔ (n = 0 ∨ n = 1) ∧ |x| = 1 := by
  have hnat : (n.factorial : ℤ) = x ^ 2 ↔ n.factorial = x.natAbs ^ 2 := by
    constructor
    · intro h
      have hZ : (n.factorial : ℤ) = (x.natAbs : ℤ) ^ 2 := by rw [h, Int.natAbs_sq]
      exact_mod_cast hZ
    · intro h
      have hZ : (n.factorial : ℤ) = (x.natAbs : ℤ) ^ 2 := by exact_mod_cast h
      rwa [Int.natAbs_sq] at hZ
  rw [hnat, Nat.factorial_eq_sq_iff, ← Int.natCast_natAbs,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.natCast_inj]
  tauto

end Int
