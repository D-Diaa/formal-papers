module

public import PaperLib.NumberTheory.SelbergDelange.Cofactor

import TauCeti.Analysis.Analytic.Binomial
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Prime-Factor Exponential Weights, Real Divisor Powers, and Co-Factor Series

Multiplicative prime-factor exponential weights $\omega_z$, $\omega_z^{\mathrm{sf}}$, and
$\Omega_z$ together with real-power divisor functions $d_\alpha(n) = d(n)^\alpha$, and the
Sathe--Selberg and Ramanujan--Wilson co-factor Dirichlet series, Euler products at $s = 1$, special
values $6 / \pi^2$, and strict real positivity on $(0, \infty)$ and $(0, 2)$.

## Main declarations

- `ArithmeticFunction.omegaPow`, `ArithmeticFunction.squarefreeOmegaPow`,
  `ArithmeticFunction.bigOmegaPow`, `ArithmeticFunction.cardDivisorsRpow`
- `ArithmeticFunction.LSeries_selbergDelangeCofactor_omegaPow_one_hasProd`,
  `ArithmeticFunction.LSeries_selbergDelangeCofactor_omegaPow_two_one`,
  `ArithmeticFunction.re_LSeries_selbergDelangeCofactor_omegaPow_ofReal_one_pos`
- `ArithmeticFunction.LSeries_selbergDelangeCofactor_squarefreeOmegaPow_one_hasProd`,
  `ArithmeticFunction.LSeries_selbergDelangeCofactor_squarefreeOmegaPow_one_one`,
  `ArithmeticFunction.re_LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_pos`
- `ArithmeticFunction.LSeries_selbergDelangeCofactor_bigOmegaPow_one_hasProd`,
  `ArithmeticFunction.LSeries_selbergDelangeCofactor_bigOmegaPow_one_ne_zero`,
  `ArithmeticFunction.re_LSeries_selbergDelangeCofactor_bigOmegaPow_ofReal_one_pos`
- `ArithmeticFunction.LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_hasProd`,
  `ArithmeticFunction.LSeries_selbergDelangeCofactor_cardDivisorsRpow_two_one`,
  `ArithmeticFunction.re_LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_pos`
-/

@[expose] public section

open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.sigma
  ArithmeticFunction.omega ArithmeticFunction.Omega Topology

namespace ArithmeticFunction

private lemma norm_div_prime_lt_one {z : ℂ} (hz : ‖z‖ < 2) (p : Nat.Primes) :
    ‖z / (p : ℂ)‖ < 1 := by
  rw [norm_div, Complex.norm_natCast]
  exact (div_lt_one (by exact_mod_cast p.prop.pos)).mpr
    (hz.trans_le (by exact_mod_cast p.prop.two_le))

/-! ### Prime-Factor Exponential Weights and Real Divisor Powers -/

section OmegaPow
variable {R : Type*} [Semiring R]
/-- Distinct-prime-factor exponential weight $\omega_z(n) = z^{\omega(n)}$ ($n \ge 1$). -/
def omegaPow (z : R) : ArithmeticFunction R := ⟨fun n ↦ if n = 0 then 0 else z ^ ω n, rfl⟩

/-- Defining formula for `ArithmeticFunction.omegaPow`. -/
theorem omegaPow_def (z : R) (n : ℕ) : omegaPow z n = if n = 0 then 0 else z ^ ω n := rfl

/-- For $n \ne 0$, `omegaPow z n = z ^ ω n`. -/
theorem omegaPow_apply_of_ne_zero (z : R) {n : ℕ} (hn : n ≠ 0) : omegaPow z n = z ^ ω n :=
  ite_eq_right hn

/-- Evaluation `omegaPow z 1 = 1`. -/
@[simp, grind =] theorem omegaPow_one (z : R) : omegaPow z 1 = 1 := by simp [omegaPow_def]

/-- Evaluation `omegaPow z p = z` at any prime $p$. -/
@[simp, grind =] theorem omegaPow_prime (z : R) {p : ℕ} (hp : p.Prime) : omegaPow z p = z := by
  rw [omegaPow_apply_of_ne_zero z hp.ne_zero, cardDistinctFactors_apply_prime hp, pow_one]

/-- Evaluation `omegaPow z (p ^ k) = z` for any prime $p$ and $k \ne 0$. -/
@[simp, grind =] theorem omegaPow_prime_pow (z : R) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    omegaPow z (p ^ k) = z := by
  rw [omegaPow_apply_of_ne_zero z (pow_ne_zero k hp.ne_zero),
    cardDistinctFactors_apply_prime_pow hp hk, pow_one]
end OmegaPow
/-- `omegaPow z` is multiplicative over any commutative semiring $R$. -/
@[arith_mult] theorem isMultiplicative_omegaPow {R : Type*} [CommSemiring R] (z : R) :
    (omegaPow z).IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.mpr ⟨omegaPow_one z, fun hm hn hmn ↦ by
    rw [omegaPow_apply_of_ne_zero z (mul_ne_zero hm hn), omegaPow_apply_of_ne_zero z hm,
      omegaPow_apply_of_ne_zero z hn, cardDistinctFactors_mul hmn, pow_add]⟩

/-- Real-to-complex compatibility for `omegaPow`. -/
@[simp, norm_cast] theorem ofReal_omegaPow (r : ℝ) (n : ℕ) :
    ((omegaPow r n : ℝ) : ℂ) = omegaPow (r : ℂ) n := by
  by_cases hn : n = 0 <;> simp [omegaPow_def, hn]

/-- Non-vacuity witness: $\omega_2 \ne \omega_3$ in `ArithmeticFunction ℂ`. -/
theorem omegaPow_two_ne_omegaPow_three : omegaPow (2 : ℂ) ≠ omegaPow (3 : ℂ) := fun h ↦ by
  have h23 : (2 : ℂ) = 3 := by simpa [omegaPow_prime _ Nat.prime_two] using DFunLike.congr_fun h 2
  norm_num at h23

section SquarefreeOmegaPow
variable {R : Type*} [CommRing R]
/-- Squarefree distinct-prime-factor weight $\omega_z^{\mathrm{sf}}(n) = \mu(n)^2 z^{\omega(n)}$. -/
def squarefreeOmegaPow (z : R) : ArithmeticFunction R :=
  ⟨fun n ↦ if n = 0 then 0 else (μ n : R) ^ 2 * z ^ ω n, rfl⟩

/-- Defining formula for `ArithmeticFunction.squarefreeOmegaPow`. -/
theorem squarefreeOmegaPow_def (z : R) (n : ℕ) :
    squarefreeOmegaPow z n = if n = 0 then 0 else (μ n : R) ^ 2 * z ^ ω n := rfl

/-- For $n \ne 0$, `squarefreeOmegaPow z n = (μ n : R) ^ 2 * z ^ ω n`. -/
theorem squarefreeOmegaPow_apply_of_ne_zero (z : R) {n : ℕ} (hn : n ≠ 0) :
    squarefreeOmegaPow z n = (μ n : R) ^ 2 * z ^ ω n := ite_eq_right hn

/-- Evaluation `squarefreeOmegaPow z 1 = 1`. -/
@[simp, grind =] theorem squarefreeOmegaPow_one (z : R) : squarefreeOmegaPow z 1 = 1 := by
  simp [squarefreeOmegaPow_def]

/-- Evaluation `squarefreeOmegaPow z p = z` at any prime $p$. -/
@[simp, grind =] theorem squarefreeOmegaPow_prime (z : R) {p : ℕ} (hp : p.Prime) :
    squarefreeOmegaPow z p = z := by
  rw [squarefreeOmegaPow_apply_of_ne_zero z hp.ne_zero, moebius_apply_prime hp,
    cardDistinctFactors_apply_prime hp]; ring

/-- Vanishing `squarefreeOmegaPow z (p ^ k) = 0` at higher prime powers $k \ge 2$. -/
@[simp, grind =] theorem squarefreeOmegaPow_prime_pow_of_two_le (z : R) {p k : ℕ} (hp : p.Prime)
    (hk : 2 ≤ k) : squarefreeOmegaPow z (p ^ k) = 0 := by
  rw [squarefreeOmegaPow_apply_of_ne_zero z (pow_ne_zero k hp.ne_zero),
    moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega), Int.cast_zero,
    zero_pow two_ne_zero, zero_mul]

/-- `squarefreeOmegaPow z` is multiplicative over any commutative ring $R$. -/
@[arith_mult] theorem isMultiplicative_squarefreeOmegaPow (z : R) :
    (squarefreeOmegaPow z).IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.mpr ⟨squarefreeOmegaPow_one z, fun hm hn hmn ↦ by
    rw [squarefreeOmegaPow_apply_of_ne_zero z (mul_ne_zero hm hn),
      squarefreeOmegaPow_apply_of_ne_zero z hm, squarefreeOmegaPow_apply_of_ne_zero z hn,
      isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul, mul_pow,
      cardDistinctFactors_mul hmn, pow_add]; ring⟩

/-- At $z = 1$, `squarefreeOmegaPow 1 n = (μ n : R) ^ 2` is the squarefree indicator. -/
theorem squarefreeOmegaPow_one_left_apply (n : ℕ) : squarefreeOmegaPow (1 : R) n = (μ n : R) ^ 2 :=
  by by_cases hn : n = 0 <;> simp [squarefreeOmegaPow_def, hn]
end SquarefreeOmegaPow
/-- Real-to-complex compatibility for `squarefreeOmegaPow`. -/
@[simp, norm_cast] theorem ofReal_squarefreeOmegaPow (r : ℝ) (n : ℕ) :
    ((squarefreeOmegaPow r n : ℝ) : ℂ) = squarefreeOmegaPow (r : ℂ) n := by
  by_cases hn : n = 0 <;> simp [squarefreeOmegaPow_def, hn]

/-- Non-vacuity witness: $\omega_1^{\mathrm{sf}} \ne \omega_1$ at $n = 4$. -/
theorem squarefreeOmegaPow_one_ne_omegaPow_one :
    squarefreeOmegaPow (1 : ℂ) ≠ omegaPow (1 : ℂ) := fun h ↦ by
  have h4 := DFunLike.congr_fun h (2 ^ 2)
  rw [squarefreeOmegaPow_prime_pow_of_two_le (1 : ℂ) Nat.prime_two le_rfl,
    omegaPow_prime_pow (1 : ℂ) Nat.prime_two two_ne_zero] at h4; exact zero_ne_one h4

section BigOmegaPow
variable {R : Type*} [Semiring R]
/-- Total-prime-factor exponential weight $\Omega_z(n) = z^{\Omega(n)}$ ($n \ge 1$). -/
def bigOmegaPow (z : R) : ArithmeticFunction R := ⟨fun n ↦ if n = 0 then 0 else z ^ Ω n, rfl⟩

/-- Defining formula for `ArithmeticFunction.bigOmegaPow`. -/
theorem bigOmegaPow_def (z : R) (n : ℕ) : bigOmegaPow z n = if n = 0 then 0 else z ^ Ω n := rfl

/-- For $n \ne 0$, `bigOmegaPow z n = z ^ Ω n`. -/
theorem bigOmegaPow_apply_of_ne_zero (z : R) {n : ℕ} (hn : n ≠ 0) : bigOmegaPow z n = z ^ Ω n :=
  ite_eq_right hn

/-- Evaluation `bigOmegaPow z 1 = 1`. -/
@[simp, grind =] theorem bigOmegaPow_one (z : R) : bigOmegaPow z 1 = 1 := by simp [bigOmegaPow_def]

/-- Evaluation `bigOmegaPow z p = z` at any prime $p$. -/
@[simp, grind =] theorem bigOmegaPow_prime (z : R) {p : ℕ} (hp : p.Prime) : bigOmegaPow z p = z :=
  by rw [bigOmegaPow_apply_of_ne_zero z hp.ne_zero, cardFactors_apply_prime hp, pow_one]

/-- Evaluation `bigOmegaPow z (p ^ k) = z ^ k` at any prime power $p^k$. -/
@[simp, grind =] theorem bigOmegaPow_prime_pow (z : R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bigOmegaPow z (p ^ k) = z ^ k := by
  rw [bigOmegaPow_apply_of_ne_zero z (pow_ne_zero k hp.ne_zero), cardFactors_apply_prime_pow hp]

/-- Complete multiplicativity of `bigOmegaPow z` on positive integers. -/
theorem bigOmegaPow_mul (z : R) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    bigOmegaPow z (m * n) = bigOmegaPow z m * bigOmegaPow z n := by
  rw [bigOmegaPow_apply_of_ne_zero z (mul_ne_zero hm hn), bigOmegaPow_apply_of_ne_zero z hm,
    bigOmegaPow_apply_of_ne_zero z hn, cardFactors_mul hm hn, pow_add]

/-- `bigOmegaPow z` is multiplicative over any semiring $R$. -/
@[arith_mult] theorem isMultiplicative_bigOmegaPow (z : R) : (bigOmegaPow z).IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.mpr ⟨bigOmegaPow_one z, fun hm hn _ ↦ bigOmegaPow_mul z hm hn⟩
end BigOmegaPow
/-- Real-to-complex compatibility for `bigOmegaPow`. -/
@[simp, norm_cast] theorem ofReal_bigOmegaPow (r : ℝ) (n : ℕ) :
    ((bigOmegaPow r n : ℝ) : ℂ) = bigOmegaPow (r : ℂ) n := by
  by_cases hn : n = 0 <;> simp [bigOmegaPow_def, hn]

/-- Non-vacuity witness: $\Omega_2 \ne \omega_2$ at $n = 4$. -/
theorem bigOmegaPow_two_ne_omegaPow_two : bigOmegaPow (2 : ℂ) ≠ omegaPow (2 : ℂ) := fun h ↦ by
  have h4 := DFunLike.congr_fun h (2 ^ 2)
  rw [bigOmegaPow_prime_pow (2 : ℂ) Nat.prime_two 2,
    omegaPow_prime_pow (2 : ℂ) Nat.prime_two two_ne_zero] at h4; norm_num at h4

/-- Real-power divisor function $d_\alpha(n) = d(n)^\alpha$ ($n \ge 1$), in $\mathbb{C}$. -/
noncomputable def cardDivisorsRpow (α : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else (((n.divisors.card : ℝ) ^ α : ℝ) : ℂ), rfl⟩

/-- Defining formula for `ArithmeticFunction.cardDivisorsRpow`. -/
theorem cardDivisorsRpow_def (α : ℝ) (n : ℕ) :
    cardDivisorsRpow α n = if n = 0 then 0 else (((n.divisors.card : ℝ) ^ α : ℝ) : ℂ) := rfl

/-- For $n \ne 0$, `cardDivisorsRpow α n = ((n.divisors.card : ℝ) ^ α : ℂ)`. -/
theorem cardDivisorsRpow_apply_of_ne_zero (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    cardDivisorsRpow α n = (((n.divisors.card : ℝ) ^ α : ℝ) : ℂ) := ite_eq_right hn

/-- Real part of `cardDivisorsRpow α n` for $n \ne 0$. -/
@[simp, grind =] theorem re_cardDivisorsRpow_of_ne_zero (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (cardDivisorsRpow α n).re = (n.divisors.card : ℝ) ^ α := by
  rw [cardDivisorsRpow_apply_of_ne_zero α hn, Complex.ofReal_re]

/-- Imaginary part of `cardDivisorsRpow α n` vanishes identically. -/
@[simp, grind =] theorem im_cardDivisorsRpow (α : ℝ) (n : ℕ) : (cardDivisorsRpow α n).im = 0 := by
  by_cases hn : n = 0 <;> simp [cardDivisorsRpow_def, hn]

/-- Evaluation `cardDivisorsRpow α 1 = 1`. -/
@[simp, grind =] theorem cardDivisorsRpow_one (α : ℝ) : cardDivisorsRpow α 1 = 1 := by
  simp [cardDivisorsRpow_def]

/-- Evaluation `cardDivisorsRpow α (p ^ k) = ((k + 1) ^ α : ℂ)` at any prime power $p^k$. -/
@[simp, grind =] theorem cardDivisorsRpow_prime_pow (α : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cardDivisorsRpow α (p ^ k) = ((((k + 1 : ℕ) : ℝ) ^ α : ℝ) : ℂ) := by
  rw [cardDivisorsRpow_apply_of_ne_zero α (pow_ne_zero k hp.ne_zero),
    ← sigma_zero_apply, sigma_zero_apply_prime_pow hp]

/-- Evaluation `cardDivisorsRpow α p = (2 ^ α : ℂ)` at any prime $p$. -/
@[simp, grind =] theorem cardDivisorsRpow_prime (α : ℝ) {p : ℕ} (hp : p.Prime) :
    cardDivisorsRpow α p = (((2 : ℝ) ^ α : ℝ) : ℂ) := by
  simpa using cardDivisorsRpow_prime_pow α hp 1

/-- `cardDivisorsRpow α` is multiplicative for every real exponent $\alpha \in \mathbb{R}$. -/
@[arith_mult] theorem isMultiplicative_cardDivisorsRpow (α : ℝ) :
    (cardDivisorsRpow α).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨cardDivisorsRpow_one α, fun {m n} hm hn hmn ↦ ?_⟩
  rw [cardDivisorsRpow_apply_of_ne_zero α (mul_ne_zero hm hn),
    cardDivisorsRpow_apply_of_ne_zero α hm, cardDivisorsRpow_apply_of_ne_zero α hn,
    ← Complex.ofReal_mul]; congr 1
  have hcard : ((m * n).divisors.card : ℝ) = (m.divisors.card : ℝ) * (n.divisors.card : ℝ) :=
    mod_cast (sigma_zero_apply (m * n)).symm.trans
      ((isMultiplicative_sigma.map_mul_of_coprime hmn).trans
        (congrArg₂ (· * ·) (sigma_zero_apply m) (sigma_zero_apply n)))
  rw [hcard, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- Non-vacuity witness: $d_1 \ne d_2$ at $n = 2$. -/
theorem cardDivisorsRpow_one_ne_cardDivisorsRpow_two :
    cardDivisorsRpow 1 ≠ cardDivisorsRpow 2 := fun h ↦ by
  have h2 := congrArg Complex.re (DFunLike.congr_fun h 2)
  rw [cardDivisorsRpow_prime 1 Nat.prime_two, cardDivisorsRpow_prime 2 Nat.prime_two,
    Complex.ofReal_re, Complex.ofReal_re] at h2; norm_num at h2

/-! ### Sathe--Selberg and Ramanujan Co-Factor Series and Euler Products -/

private lemma summable_prime_discrepancy_of_eq {f : ℕ → ℂ} {z : ℂ} (σ₀ : ℝ)
    (hfp : ∀ {p : ℕ}, p.Prime → f p = z) :
    Summable (fun p : Nat.Primes ↦ ‖f (p : ℕ) - z‖ * (p : ℝ) ^ (-σ₀)) :=
  summable_zero.congr fun p ↦ by rw [hfp p.prop, sub_self, norm_zero, zero_mul]

private lemma eq_six_div_pi_sq_of_hasProd {g : Nat.Primes → ℂ} {L : ℂ} (hp : HasProd g L)
    (hg : ∀ p : Nat.Primes, g p = 1 - 1 / (p : ℂ) ^ 2) : L = 6 / (Real.pi : ℂ) ^ 2 :=
  (hp.congr_fun fun p ↦ (hg p).symm).unique EulerProduct.hasProd_primes_one_sub_inv_sq

private def RealCofactorEuler (z : ℂ) (f : ArithmeticFunction ℂ) (a : ℝ) (d : Nat.Primes → ℝ) :
    Prop :=
  HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ)) ^ a * d p)
      (LSeries (selbergDelangeCofactor z f ·) 1).re ∧
    LSeries (selbergDelangeCofactor z f ·) 1 =
      (((LSeries (selbergDelangeCofactor z f ·) 1).re : ℝ) : ℂ) ∧
    0 < (LSeries (selbergDelangeCofactor z f ·) 1).re

private lemma cofactor_one_real_euler {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    {z : ℂ} {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hσ₁ : σ₀ ≤ 1) (hfp : ∀ {p : ℕ}, p.Prime → f p = z)
    (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
      ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)))
    (a : ℝ) (d : Nat.Primes → ℝ) (hd_pos : ∀ p, 0 < d p)
    (hloc : ∀ p : Nat.Primes, (1 - 1 / (p : ℂ)) ^ z * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k =
      (1 - 1 / (p : ℂ)) ^ (a : ℂ) * (d p : ℂ)) : RealCofactorEuler z f a d := by
  let c : Nat.Primes → ℝ := fun p ↦ (1 - 1 / (p : ℝ)) ^ a * d p
  have h1_pos (p : Nat.Primes) : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr p.prop.pos)).mpr (by exact_mod_cast p.prop.one_lt))
  have hc_pos (p : Nat.Primes) : 0 < c p := mul_pos (Real.rpow_pos_of_pos (h1_pos p) a) (hd_pos p)
  have hc_eq (p : Nat.Primes) :
      (c p : ℂ) = (1 - 1 / (p : ℂ)) ^ z * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k := by
    rw [hloc p]; dsimp [c]; rw [Complex.ofReal_mul, Complex.ofReal_cpow (h1_pos p).le]; push_cast
    rfl
  set L : ℂ := LSeries (selbergDelangeCofactor z f ·) 1
  have hp : HasProd (fun p ↦ (c p : ℂ)) L :=
    (LSeries_selbergDelangeCofactor_one_eulerProduct_hasProd hf hσ₀
      (summable_prime_discrepancy_of_eq σ₀ hfp) hpow hσ₁).congr_fun hc_eq
  have hL0 : L ≠ 0 := LSeries_selbergDelangeCofactor_one_ne_zero hf hσ₀
    (summable_prime_discrepancy_of_eq σ₀ hfp) hpow hσ₁ fun p ↦
      right_ne_zero_of_mul (hc_eq p ▸ Complex.ofReal_ne_zero.mpr (hc_pos p).ne')
  have hre : HasProd c L.re :=
    ((Complex.continuous_re.tendsto L).comp hp).congr fun _ ↦ by simp [← Complex.ofReal_prod]
  have him : L.im = 0 := tendsto_nhds_unique
    (((Complex.continuous_im.tendsto L).comp hp).congr fun _ ↦ by simp [← Complex.ofReal_prod])
    tendsto_const_nhds
  have hL_eq : L = ((L.re : ℝ) : ℂ) := Complex.ext rfl him
  exact ⟨hre, hL_eq, lt_of_le_of_ne
    (ge_of_tendsto' hre fun _ ↦ (Finset.prod_pos fun p _ ↦ hc_pos p).le)
    fun h0 ↦ hL0 (hL_eq.trans (Complex.ofReal_eq_zero.mpr h0.symm))⟩

private lemma summable_omegaPow_tail (z : ℂ) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      ‖omegaPow z ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)) :=
  summable_prime_pow_tail_of_norm_le_mul_pow hσ₀ (norm_nonneg z) zero_le_one
    (Real.one_lt_rpow one_lt_two (by linarith)) fun p hp _ hk ↦ by
      rw [omegaPow_prime_pow z hp (by omega), one_pow, mul_one]

/-- Absolute convergence of $L(g_z(\omega_z), s)$ on $\mathrm{Re}(s) > 1 / 2$. -/
theorem LSeriesSummable_selbergDelangeCofactor_omegaPow (z : ℂ) {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (selbergDelangeCofactor z (omegaPow z) ·) s :=
  LSeriesSummable_selbergDelangeCofactor (isMultiplicative_omegaPow z)
    (by linarith : (1 / 2 : ℝ) < (1 / 2 + s.re) / 2)
    (summable_prime_discrepancy_of_eq _ (omegaPow_prime z))
    (summable_omegaPow_tail z (by linarith)) (by linarith)

private lemma omegaPow_local_factor_one (z : ℂ) (p : Nat.Primes) :
    (1 - 1 / (p : ℂ)) ^ z * ∑' k : ℕ, omegaPow z ((p : ℕ) ^ k) / (p : ℂ) ^ k =
      (1 - 1 / (p : ℂ)) ^ (z - 1) * (1 + (z - 1) / (p : ℂ)) := by
  set w : ℂ := 1 / (p : ℂ)
  have hw_norm : ‖w‖ < 1 := norm_div_prime_lt_one (by norm_num) p
  have h1w : (1 : ℂ) - w ≠ 0 := Units.val_oneSub _ hw_norm ▸ (Units.oneSub _ hw_norm).ne_zero
  have htail : (fun k : ℕ ↦ omegaPow z ((p : ℕ) ^ (k + 1)) / (p : ℂ) ^ (k + 1)) =
      fun k : ℕ ↦ z * w * w ^ k := by
    ext k; rw [omegaPow_prime_pow z p.prop (Nat.succ_ne_zero k)]
    dsimp [w]; rw [one_div_pow, pow_succ', div_eq_mul_inv, one_div]; ring
  have hloc_sum : Summable (fun k : ℕ ↦ omegaPow z ((p : ℕ) ^ k) / (p : ℂ) ^ k) := by
    rw [← summable_nat_add_iff 1, htail]
    exact (summable_geometric_of_norm_lt_one hw_norm).mul_left _
  have htsum : ∑' k : ℕ, omegaPow z ((p : ℕ) ^ k) / (p : ℂ) ^ k =
      (1 - w) ^ (-1 : ℂ) * (1 + (z - 1) * w) := by
    rw [hloc_sum.tsum_eq_zero_add]; simp only [pow_zero, omegaPow_one, div_one]
    rw [htail, tsum_mul_left, tsum_geometric_of_norm_lt_one hw_norm, Complex.cpow_neg_one]
    field_simp [h1w]; ring
  change (1 - w) ^ z * _ = _
  rw [htsum, ← mul_assoc, ← Complex.cpow_add _ _ h1w, show z + (-1 : ℂ) = z - 1 by ring]
  dsimp [w]; ring

/-- **Sathe--Selberg Euler product for $\omega_z$ at $s = 1$** (`HasProd` form). -/
theorem LSeries_selbergDelangeCofactor_omegaPow_one_hasProd (z : ℂ) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) ^ (z - 1) * (1 + (z - 1) / (p : ℂ)))
      (LSeries (selbergDelangeCofactor z (omegaPow z) ·) 1) :=
  (LSeries_selbergDelangeCofactor_one_eulerProduct_hasProd (isMultiplicative_omegaPow z)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) (summable_prime_discrepancy_of_eq _ (omegaPow_prime z))
    (summable_omegaPow_tail z (by norm_num)) (by norm_num)).congr_fun fun p ↦
      (omegaPow_local_factor_one z p).symm

/-- **Sathe--Selberg Euler product for $\omega_z$ at $s = 1$** (`tprod` form). -/
theorem LSeries_selbergDelangeCofactor_omegaPow_one_tprod (z : ℂ) :
    ∏' p : Nat.Primes, ((1 - 1 / (p : ℂ)) ^ (z - 1) * (1 + (z - 1) / (p : ℂ))) =
      LSeries (selbergDelangeCofactor z (omegaPow z) ·) 1 :=
  (LSeries_selbergDelangeCofactor_omegaPow_one_hasProd z).tprod_eq

/-- Evaluation $L(g_2(\omega_2), 1) = 6 / \pi^2$. -/
theorem LSeries_selbergDelangeCofactor_omegaPow_two_one :
    LSeries (selbergDelangeCofactor 2 (omegaPow 2) ·) 1 = 6 / (Real.pi : ℂ) ^ 2 :=
  eq_six_div_pi_sq_of_hasProd (LSeries_selbergDelangeCofactor_omegaPow_one_hasProd 2) fun _ ↦ by
    rw [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one]; ring

private lemma omegaPow_real_aux {r : ℝ} (hr : 0 < r) :
    RealCofactorEuler (r : ℂ) (omegaPow (r : ℂ)) (r - 1) (fun p ↦ 1 + (r - 1) / (p : ℝ)) :=
  cofactor_one_real_euler (isMultiplicative_omegaPow (r : ℂ)) (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (by norm_num) (omegaPow_prime (r : ℂ)) (summable_omegaPow_tail _ (by norm_num)) (r - 1) _
    (fun p ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hlt : -1 / (p : ℝ) < (r - 1) / (p : ℝ) :=
        div_lt_div_of_pos_right (by linarith) (by linarith)
      have hle : -(1 / 2 : ℝ) ≤ -1 / (p : ℝ) := by
        rw [neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le zero_lt_two hp2
      linarith)
    fun _ ↦ by rw [omegaPow_local_factor_one]; push_cast; rfl

/-- Real Euler product `HasProd` for $\mathrm{Re}\,L(g_r(\omega_r), 1)$ for $r > 0$. -/
theorem LSeries_selbergDelangeCofactor_omegaPow_ofReal_one_hasProd_re {r : ℝ} (hr : 0 < r) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ)) ^ (r - 1) * (1 + (r - 1) / (p : ℝ)))
      (LSeries (selbergDelangeCofactor (r : ℂ) (omegaPow (r : ℂ)) ·) 1).re :=
  (omegaPow_real_aux hr).1

/-- For real $r > 0$, $L(g_r(\omega_r), 1)$ is real-valued (`L = (L.re : ℂ)`). -/
theorem LSeries_selbergDelangeCofactor_omegaPow_ofReal_one_eq_ofReal {r : ℝ} (hr : 0 < r) :
    LSeries (selbergDelangeCofactor (r : ℂ) (omegaPow (r : ℂ)) ·) 1 =
      (((LSeries (selbergDelangeCofactor (r : ℂ) (omegaPow (r : ℂ)) ·) 1).re : ℝ) : ℂ) :=
  (omegaPow_real_aux hr).2.1

/-- Strict positivity $\mathrm{Re}\,L(g_r(\omega_r), 1) > 0$ for every real $r > 0$. -/
theorem re_LSeries_selbergDelangeCofactor_omegaPow_ofReal_one_pos {r : ℝ} (hr : 0 < r) :
    0 < (LSeries (selbergDelangeCofactor (r : ℂ) (omegaPow (r : ℂ)) ·) 1).re :=
  (omegaPow_real_aux hr).2.2

private lemma summable_squarefreeOmegaPow_tail (z : ℂ) (σ₀ : ℝ) :
    Summable (fun pk : Nat.Primes × ℕ ↦ ‖squarefreeOmegaPow z ((pk.1 : ℕ) ^ (pk.2 + 2))‖ *
      (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)) :=
  summable_zero.congr fun pk ↦ by
    rw [squarefreeOmegaPow_prime_pow_of_two_le z pk.1.prop (by omega), norm_zero, zero_mul]

/-- Absolute convergence of $L(g_z(\omega_z^{\mathrm{sf}}), s)$ on $\mathrm{Re}(s) > 1 / 2$. -/
theorem LSeriesSummable_selbergDelangeCofactor_squarefreeOmegaPow (z : ℂ) {s : ℂ}
    (hs : 1 / 2 < s.re) : LSeriesSummable (selbergDelangeCofactor z (squarefreeOmegaPow z) ·) s :=
  LSeriesSummable_selbergDelangeCofactor (isMultiplicative_squarefreeOmegaPow z)
    (by linarith : (1 / 2 : ℝ) < (1 / 2 + s.re) / 2)
    (summable_prime_discrepancy_of_eq _ (squarefreeOmegaPow_prime z))
    (summable_squarefreeOmegaPow_tail z _) (by linarith)

private lemma squarefreeOmegaPow_local_tsum_one (z : ℂ) (p : Nat.Primes) :
    ∑' k : ℕ, squarefreeOmegaPow z ((p : ℕ) ^ k) / (p : ℂ) ^ k = 1 + z / (p : ℂ) := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, squarefreeOmegaPow_prime z p.prop]
  · intro k hk
    rw [squarefreeOmegaPow_prime_pow_of_two_le z p.prop
      (Nat.le_of_not_lt (Finset.mem_range.mpr.mt hk)), zero_div]

/-- **Sathe--Selberg Euler product for $\omega_z^{\mathrm{sf}}$ at $s = 1$** (`HasProd` form). -/
theorem LSeries_selbergDelangeCofactor_squarefreeOmegaPow_one_hasProd (z : ℂ) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) ^ z * (1 + z / (p : ℂ)))
      (LSeries (selbergDelangeCofactor z (squarefreeOmegaPow z) ·) 1) :=
  (LSeries_selbergDelangeCofactor_one_eulerProduct_hasProd (isMultiplicative_squarefreeOmegaPow z)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (summable_prime_discrepancy_of_eq _ (squarefreeOmegaPow_prime z))
    (summable_squarefreeOmegaPow_tail z _) (by norm_num)).congr_fun fun p ↦ by
      rw [squarefreeOmegaPow_local_tsum_one z p]

/-- **Sathe--Selberg Euler product for $\omega_z^{\mathrm{sf}}$ at $s = 1$** (`tprod` form). -/
theorem LSeries_selbergDelangeCofactor_squarefreeOmegaPow_one_tprod (z : ℂ) :
    ∏' p : Nat.Primes, ((1 - 1 / (p : ℂ)) ^ z * (1 + z / (p : ℂ))) =
      LSeries (selbergDelangeCofactor z (squarefreeOmegaPow z) ·) 1 :=
  (LSeries_selbergDelangeCofactor_squarefreeOmegaPow_one_hasProd z).tprod_eq

/-- Evaluation $L(g_1(\omega_1^{\mathrm{sf}}), 1) = 6 / \pi^2$. -/
theorem LSeries_selbergDelangeCofactor_squarefreeOmegaPow_one_one :
    LSeries (selbergDelangeCofactor 1 (squarefreeOmegaPow 1) ·) 1 = 6 / (Real.pi : ℂ) ^ 2 :=
  eq_six_div_pi_sq_of_hasProd
    (LSeries_selbergDelangeCofactor_squarefreeOmegaPow_one_hasProd 1) fun _ ↦ by
      rw [Complex.cpow_one]; ring

private lemma squarefreeOmegaPow_real_aux {r : ℝ} (hr : 0 < r) :
    RealCofactorEuler (r : ℂ) (squarefreeOmegaPow (r : ℂ)) r (fun p ↦ 1 + r / (p : ℝ)) :=
  cofactor_one_real_euler (isMultiplicative_squarefreeOmegaPow (r : ℂ))
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) (by norm_num) (squarefreeOmegaPow_prime (r : ℂ))
    (summable_squarefreeOmegaPow_tail _ _) r _
    (fun p ↦ add_pos zero_lt_one (div_pos hr (Nat.cast_pos.mpr p.prop.pos))) fun _ ↦ by
      rw [squarefreeOmegaPow_local_tsum_one]; push_cast; rfl

/-- Real Euler product `HasProd` for $\mathrm{Re}\,L(g_r(\omega_r^{\mathrm{sf}}), 1)$ ($r > 0$). -/
theorem LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_hasProd_re {r : ℝ}
    (hr : 0 < r) : HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ)) ^ r * (1 + r / (p : ℝ)))
      (LSeries (selbergDelangeCofactor (r : ℂ) (squarefreeOmegaPow (r : ℂ)) ·) 1).re :=
  (squarefreeOmegaPow_real_aux hr).1

/-- For real $r > 0$, $L(g_r(\omega_r^{\mathrm{sf}}), 1)$ is real-valued (`L = (L.re : ℂ)`). -/
theorem LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_eq_ofReal {r : ℝ}
    (hr : 0 < r) : LSeries (selbergDelangeCofactor (r : ℂ) (squarefreeOmegaPow (r : ℂ)) ·) 1 =
      (((LSeries (selbergDelangeCofactor (r : ℂ) (squarefreeOmegaPow (r : ℂ)) ·) 1).re : ℝ) : ℂ) :=
  (squarefreeOmegaPow_real_aux hr).2.1

/-- Strict positivity $\mathrm{Re}\,L(g_r(\omega_r^{\mathrm{sf}}), 1) > 0$ for every $r > 0$. -/
theorem re_LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_pos {r : ℝ} (hr : 0 < r) :
    0 < (LSeries (selbergDelangeCofactor (r : ℂ) (squarefreeOmegaPow (r : ℂ)) ·) 1).re :=
  (squarefreeOmegaPow_real_aux hr).2.2

private lemma summable_bigOmegaPow_tail {z : ℂ} {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
    (hz : ‖z‖ < (2 : ℝ) ^ σ₀) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      ‖bigOmegaPow z ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)) :=
  summable_prime_pow_tail_of_norm_le_mul_pow hσ₀ zero_le_one (norm_nonneg z) hz fun p hp k _ ↦ by
    rw [bigOmegaPow_prime_pow z hp k, norm_pow, one_mul]

/-- Absolute convergence of $L(g_z(\Omega_z), s)$ on $\mathrm{Re}(s) \ge \sigma_0$ when $\sigma_0 >
1 / 2$ and $\|z\| < 2^{\sigma_0}$. -/
theorem LSeriesSummable_selbergDelangeCofactor_bigOmegaPow {z : ℂ} {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
    (hz : ‖z‖ < (2 : ℝ) ^ σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    LSeriesSummable (selbergDelangeCofactor z (bigOmegaPow z) ·) s :=
  LSeriesSummable_selbergDelangeCofactor (isMultiplicative_bigOmegaPow z) hσ₀
    (summable_prime_discrepancy_of_eq _ (bigOmegaPow_prime z))
    (summable_bigOmegaPow_tail hσ₀ hz) hs

/-- Existence of $\sigma_0 \in (1 / 2, 1)$ with absolute convergence on $\mathrm{Re}(s) \ge
\sigma_0$ whenever $\|z\| < 2$. -/
theorem exists_sigma_Ioo_LSeriesSummable_bigOmegaPow {z : ℂ} (hz : ‖z‖ < 2) :
    ∃ σ₀ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ {s : ℂ}, σ₀ ≤ s.re →
        LSeriesSummable (selbergDelangeCofactor z (bigOmegaPow z) ·) s := by
  set w : ℝ := (max ‖z‖ 1 + 2) / 2
  have hw_ge : 3 / 2 ≤ w := by dsimp [w]; linarith [le_max_right ‖z‖ 1]
  have hw_lt : w < 2 := by dsimp [w]; linarith [max_lt hz one_lt_two]
  have hzw : ‖z‖ < w := by dsimp [w]; linarith [le_max_left ‖z‖ 1, max_lt hz one_lt_two]
  set σ₀ : ℝ := Real.log w / Real.log 2
  have h2σ : (2 : ℝ) ^ σ₀ = w := by
    dsimp [σ₀]; rw [Real.rpow_def_of_pos zero_lt_two,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by linarith)]
  have hgt : 1 / 2 < σ₀ := by
    rw [← Real.rpow_lt_rpow_left_iff one_lt_two, h2σ]
    have h21 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; norm_num
    exact (sq_lt_sq₀ (by positivity) (by linarith)).mp (by nlinarith)
  have hlt : σ₀ < 1 := by
    rw [← Real.rpow_lt_rpow_left_iff one_lt_two, h2σ, Real.rpow_one]; exact hw_lt
  exact ⟨σ₀, ⟨hgt, hlt⟩, fun hs ↦
    LSeriesSummable_selbergDelangeCofactor_bigOmegaPow hgt (h2σ.symm ▸ hzw) hs⟩

private lemma bigOmegaPow_local_tsum_one {z : ℂ} (hz : ‖z‖ < 2) (p : Nat.Primes) :
    ∑' k : ℕ, bigOmegaPow z ((p : ℕ) ^ k) / (p : ℂ) ^ k = (1 - z / (p : ℂ))⁻¹ := by
  have hterm : (fun k : ℕ ↦ bigOmegaPow z ((p : ℕ) ^ k) / (p : ℂ) ^ k) =
      fun k : ℕ ↦ (z / (p : ℂ)) ^ k := by ext k; rw [bigOmegaPow_prime_pow z p.prop k, div_pow]
  rw [hterm, tsum_geometric_of_norm_lt_one (norm_div_prime_lt_one hz p)]

/-- **Sathe--Selberg Euler product for $\Omega_z$ at $s = 1$** (`HasProd` form) for $\|z\| < 2$. -/
theorem LSeries_selbergDelangeCofactor_bigOmegaPow_one_hasProd {z : ℂ} (hz : ‖z‖ < 2) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) ^ z * (1 - z / (p : ℂ))⁻¹)
      (LSeries (selbergDelangeCofactor z (bigOmegaPow z) ·) 1) :=
  (LSeries_selbergDelangeCofactor_one_eulerProduct_hasProd (isMultiplicative_bigOmegaPow z)
    (by norm_num : (1 / 2 : ℝ) < 1) (summable_prime_discrepancy_of_eq _ (bigOmegaPow_prime z))
    (summable_bigOmegaPow_tail (by norm_num) (by simpa using hz)) le_rfl).congr_fun fun p ↦ by
      rw [bigOmegaPow_local_tsum_one hz p]

/-- **Sathe--Selberg Euler product for $\Omega_z$ at $s = 1$** (`tprod` form) for $\|z\| < 2$. -/
theorem LSeries_selbergDelangeCofactor_bigOmegaPow_one_tprod {z : ℂ} (hz : ‖z‖ < 2) :
    ∏' p : Nat.Primes, ((1 - 1 / (p : ℂ)) ^ z * (1 - z / (p : ℂ))⁻¹) =
      LSeries (selbergDelangeCofactor z (bigOmegaPow z) ·) 1 :=
  (LSeries_selbergDelangeCofactor_bigOmegaPow_one_hasProd hz).tprod_eq

/-- Nonvanishing $L(g_z(\Omega_z), 1) \ne 0$ throughout the disk $\|z\| < 2$. -/
theorem LSeries_selbergDelangeCofactor_bigOmegaPow_one_ne_zero {z : ℂ} (hz : ‖z‖ < 2) :
    LSeries (selbergDelangeCofactor z (bigOmegaPow z) ·) 1 ≠ 0 :=
  LSeries_selbergDelangeCofactor_one_ne_zero (isMultiplicative_bigOmegaPow z)
    (by norm_num : (1 / 2 : ℝ) < 1) (summable_prime_discrepancy_of_eq _ (bigOmegaPow_prime z))
    (summable_bigOmegaPow_tail (by norm_num) (by simpa using hz)) le_rfl fun p ↦ by
      rw [bigOmegaPow_local_tsum_one hz p]
      have hnorm := norm_div_prime_lt_one hz p
      exact inv_ne_zero (Units.val_oneSub _ hnorm ▸ (Units.oneSub _ hnorm).ne_zero)

private lemma bigOmegaPow_real_aux {r : ℝ} (hr₀ : 0 < r) (hr₂ : r < 2) :
    RealCofactorEuler (r : ℂ) (bigOmegaPow (r : ℂ)) r (fun p ↦ (1 - r / (p : ℝ))⁻¹) :=
  have hzr : ‖(r : ℂ)‖ < 2 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  cofactor_one_real_euler (isMultiplicative_bigOmegaPow (r : ℂ)) (by norm_num : (1 / 2 : ℝ) < 1)
    le_rfl (bigOmegaPow_prime (r : ℂ))
    (summable_bigOmegaPow_tail (by norm_num) (by simpa using hzr)) r _
    (fun p ↦ inv_pos.mpr <| sub_pos.mpr <| (div_lt_one (Nat.cast_pos.mpr p.prop.pos)).mpr <|
      hr₂.trans_le (by exact_mod_cast p.prop.two_le))
    fun _ ↦ by rw [bigOmegaPow_local_tsum_one hzr]; push_cast; rfl

/-- Real Euler product `HasProd` for $\mathrm{Re}\,L(g_r(\Omega_r), 1)$ for $r \in (0, 2)$. -/
theorem LSeries_selbergDelangeCofactor_bigOmegaPow_ofReal_one_hasProd_re {r : ℝ} (hr₀ : 0 < r)
    (hr₂ : r < 2) : HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ)) ^ r * (1 - r / (p : ℝ))⁻¹)
      (LSeries (selbergDelangeCofactor (r : ℂ) (bigOmegaPow (r : ℂ)) ·) 1).re :=
  (bigOmegaPow_real_aux hr₀ hr₂).1

/-- For $r \in (0, 2)$, $L(g_r(\Omega_r), 1)$ is real-valued (`L = (L.re : ℂ)`). -/
theorem LSeries_selbergDelangeCofactor_bigOmegaPow_ofReal_one_eq_ofReal {r : ℝ} (hr₀ : 0 < r)
    (hr₂ : r < 2) : LSeries (selbergDelangeCofactor (r : ℂ) (bigOmegaPow (r : ℂ)) ·) 1 =
      (((LSeries (selbergDelangeCofactor (r : ℂ) (bigOmegaPow (r : ℂ)) ·) 1).re : ℝ) : ℂ) :=
  (bigOmegaPow_real_aux hr₀ hr₂).2.1

/-- Strict positivity $\mathrm{Re}\,L(g_r(\Omega_r), 1) > 0$ for all real $r \in (0, 2)$. -/
theorem re_LSeries_selbergDelangeCofactor_bigOmegaPow_ofReal_one_pos {r : ℝ} (hr₀ : 0 < r)
    (hr₂ : r < 2) : 0 < (LSeries (selbergDelangeCofactor (r : ℂ) (bigOmegaPow (r : ℂ)) ·) 1).re :=
  (bigOmegaPow_real_aux hr₀ hr₂).2.2

private lemma summable_cardDivisorsRpow_tail (α : ℝ) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Summable (fun pk : Nat.Primes × ℕ ↦ ‖cardDivisorsRpow α ((pk.1 : ℕ) ^ (pk.2 + 2))‖ *
      (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)) := by
  let m : ℕ := ⌈max α 0⌉₊; let ε : ℝ := 1 / (4 * ((m : ℝ) + 1))
  obtain ⟨C₀, hC₀, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (by positivity : 0 < ε)
  have hmε : (m : ℝ) * ε < σ₀ := by
    have : (m : ℝ) * ε < 1 / 2 := by
      dsimp [ε]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  refine summable_prime_pow_tail_of_norm_le_mul_pow hσ₀ (C := C₀ ^ m) (by positivity)
    (M := (2 : ℝ) ^ ((m : ℝ) * ε)) (by positivity)
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hmε) fun p hp k _ ↦ ?_
  rw [cardDivisorsRpow_prime_pow α hp k, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hk1 : (k + 1 : ℝ) ≤ C₀ * ((2 : ℝ) ^ ε) ^ k := by
    have h2k := hdiv (2 ^ k)
    have hcard : ((2 ^ k : ℕ).divisors.card : ℝ) = k + 1 :=
      mod_cast (sigma_zero_apply (2 ^ k)).symm.trans (sigma_zero_apply_prime_pow Nat.prime_two)
    rwa [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) ε, Real.rpow_mul zero_le_two,
      Real.rpow_natCast] at h2k
  calc
    ((k + 1 : ℕ) : ℝ) ^ α ≤ ((k + 1 : ℕ) : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 k)
        ((le_max_left α 0).trans (Nat.le_ceil _))
    _ = (k + 1 : ℝ) ^ m := by rw [Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    _ ≤ (C₀ * ((2 : ℝ) ^ ε) ^ k) ^ m := pow_le_pow_left₀ (by positivity) hk1 m
    _ = C₀ ^ m * ((2 : ℝ) ^ ((m : ℝ) * ε)) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k m, pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ε) m,
        ← Real.rpow_mul zero_le_two, mul_comm ε (m : ℝ)]

/-- Absolute convergence of $L(g_{2^\alpha}(d_\alpha), s)$ on $\mathrm{Re}(s) > 1 / 2$. -/
theorem LSeriesSummable_selbergDelangeCofactor_cardDivisorsRpow (α : ℝ) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    LSeriesSummable (selbergDelangeCofactor (((2 : ℝ) ^ α : ℝ) : ℂ) (cardDivisorsRpow α) ·) s :=
  LSeriesSummable_selbergDelangeCofactor (isMultiplicative_cardDivisorsRpow α)
    (by linarith : (1 / 2 : ℝ) < (1 / 2 + s.re) / 2)
    (summable_prime_discrepancy_of_eq _ (cardDivisorsRpow_prime α))
    (summable_cardDivisorsRpow_tail α (by linarith)) (by linarith)

/-- Local summability of $\sum_{k = 0}^\infty (k + 1)^\alpha / p^k$ for all $\alpha \in \mathbb{R}$
and primes $p$. -/
theorem summable_cardDivisorsRpow_local_one (α : ℝ) (p : Nat.Primes) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ α) / (p : ℝ) ^ k) := by
  have hp := summable_prime_pow_mul_cpow_of_tail (f := cardDivisorsRpow α) (σ₀ := 3 / 4)
    (summable_cardDivisorsRpow_tail α (by norm_num)) (s := 1) (by norm_num) p
  refine (Complex.reCLM.summable hp).congr fun k ↦ ?_
  have hterm : cardDivisorsRpow α ((p : ℕ) ^ k) * ((p : ℂ) ^ (-(1 : ℂ))) ^ k =
      ((((k + 1 : ℝ) ^ α / (p : ℝ) ^ k : ℝ)) : ℂ) := by
    rw [cardDivisorsRpow_prime_pow α p.prop k, Complex.cpow_neg_one, ← one_div, one_div_pow,
      mul_one_div]; push_cast; rfl
  rw [Complex.reCLM_apply, hterm, Complex.ofReal_re]

/-- **Ramanujan--Wilson Euler product for $d_\alpha$ at $s = 1$** (`HasProd` form). -/
theorem LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_hasProd (α : ℝ) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) ^ (((2 : ℝ) ^ α : ℝ) : ℂ) *
        ∑' k : ℕ, (((k + 1 : ℝ) ^ α : ℝ) : ℂ) / (p : ℂ) ^ k)
      (LSeries (selbergDelangeCofactor (((2 : ℝ) ^ α : ℝ) : ℂ) (cardDivisorsRpow α) ·) 1) :=
  (LSeries_selbergDelangeCofactor_one_eulerProduct_hasProd (isMultiplicative_cardDivisorsRpow α)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (summable_prime_discrepancy_of_eq _ (cardDivisorsRpow_prime α))
    (summable_cardDivisorsRpow_tail α (by norm_num)) (by norm_num)).congr_fun fun p ↦
      congrArg _ (tsum_congr fun k ↦ by
        rw [cardDivisorsRpow_prime_pow α p.prop k, Nat.cast_add, Nat.cast_one]).symm

/-- **Ramanujan--Wilson Euler product for $d_\alpha$ at $s = 1$** (`tprod` form). -/
theorem LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_tprod (α : ℝ) :
    ∏' p : Nat.Primes, ((1 - 1 / (p : ℂ)) ^ (((2 : ℝ) ^ α : ℝ) : ℂ) *
        ∑' k : ℕ, (((k + 1 : ℝ) ^ α : ℝ) : ℂ) / (p : ℂ) ^ k) =
      LSeries (selbergDelangeCofactor (((2 : ℝ) ^ α : ℝ) : ℂ) (cardDivisorsRpow α) ·) 1 :=
  (LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_hasProd α).tprod_eq

private lemma cardDivisorsRpow_real_aux (α : ℝ) :
    RealCofactorEuler (((2 : ℝ) ^ α : ℝ) : ℂ) (cardDivisorsRpow α) ((2 : ℝ) ^ α)
      (fun p ↦ ∑' k : ℕ, ((k + 1 : ℝ) ^ α) / (p : ℝ) ^ k) :=
  cofactor_one_real_euler (isMultiplicative_cardDivisorsRpow α)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) (by norm_num) (cardDivisorsRpow_prime α)
    (summable_cardDivisorsRpow_tail α (by norm_num)) ((2 : ℝ) ^ α) _
    (fun p ↦ (summable_cardDivisorsRpow_local_one α p).tsum_pos (fun _ ↦ by positivity) 0 (by simp))
    fun p ↦ by
      rw [Complex.ofReal_tsum]; refine congrArg _ (tsum_congr fun k ↦ ?_)
      rw [cardDivisorsRpow_prime_pow α p.prop k, Nat.cast_add, Nat.cast_one]; push_cast; rfl

/-- Real Euler product `HasProd` for $\mathrm{Re}\,L(g_{2^\alpha}(d_\alpha), 1)$. -/
theorem LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_hasProd_re (α : ℝ) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ)) ^ ((2 : ℝ) ^ α) *
        ∑' k : ℕ, ((k + 1 : ℝ) ^ α) / (p : ℝ) ^ k)
      (LSeries (selbergDelangeCofactor (((2 : ℝ) ^ α : ℝ) : ℂ) (cardDivisorsRpow α) ·) 1).re :=
  (cardDivisorsRpow_real_aux α).1

/-- For every $\alpha \in \mathbb{R}$, $L(g_{2^\alpha}(d_\alpha), 1)$ is real-valued. -/
theorem LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_eq_ofReal (α : ℝ) :
    LSeries (selbergDelangeCofactor (((2 : ℝ) ^ α : ℝ) : ℂ) (cardDivisorsRpow α) ·) 1 =
      (((LSeries (selbergDelangeCofactor (((2 : ℝ) ^ α : ℝ) : ℂ) (cardDivisorsRpow α) ·) 1).re :
        ℝ) : ℂ) :=
  (cardDivisorsRpow_real_aux α).2.1

/-- Strict positivity $\mathrm{Re}\,L(g_{2^\alpha}(d_\alpha), 1) > 0$ for all $\alpha \in
\mathbb{R}$. -/
theorem re_LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_pos (α : ℝ) :
    0 < (LSeries (selbergDelangeCofactor (((2 : ℝ) ^ α : ℝ) : ℂ) (cardDivisorsRpow α) ·) 1).re :=
  (cardDivisorsRpow_real_aux α).2.2

private lemma hasSum_add_one_sq_mul_pow {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℂ) ^ 2) * w ^ k) ((1 + w) / (1 - w) ^ 3) := by
  have hmc3 (k : ℕ) : 2 * Ring.multichoose (3 : ℂ) k = (k + 1 : ℂ) * (k + 2 : ℂ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : (3 : ℂ) = 2 + 1 := by norm_num
      rw [h3, Ring.multichoose_succ_succ, Ring.multichoose_two, ← h3, mul_add, ih]
      push_cast; ring
  have h3 := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := 3) hw
  have hsub := (h3.mul_left 2).sub
    (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := 2) hw)
  have h1w : (1 : ℂ) - w ≠ 0 := Units.val_oneSub _ hw ▸ (Units.oneSub _ hw).ne_zero
  have hrhs : 2 * (1 / (1 - w) ^ (3 : ℂ)) - 1 / (1 - w) ^ (2 : ℂ) = (1 + w) / (1 - w) ^ 3 := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    field_simp [h1w]; ring
  rw [hrhs] at hsub
  exact hsub.congr_fun fun k ↦ by rw [← mul_assoc 2, hmc3 k, Ring.multichoose_two]; ring

/-- Ramanujan's evaluation $L(g_4(d_2), 1) = 6 / \pi^2$. -/
theorem LSeries_selbergDelangeCofactor_cardDivisorsRpow_two_one :
    LSeries (selbergDelangeCofactor 4 (cardDivisorsRpow 2) ·) 1 = 6 / (Real.pi : ℂ) ^ 2 := by
  have hp := LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_hasProd 2
  rw [show (((2 : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) = 4 by norm_num] at hp
  refine eq_six_div_pi_sq_of_hasProd hp fun p ↦ ?_
  set w : ℂ := 1 / (p : ℂ)
  have hw_norm : ‖w‖ < 1 := norm_div_prime_lt_one (by norm_num) p
  have h1w : (1 : ℂ) - w ≠ 0 := Units.val_oneSub _ hw_norm ▸ (Units.oneSub _ hw_norm).ne_zero
  have hterm : (fun k : ℕ ↦ (((k + 1 : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ k) =
      fun k : ℕ ↦ ((k + 1 : ℂ) ^ 2) * w ^ k := by
    ext k; rw [Real.rpow_two]; dsimp [w]; rw [one_div_pow, mul_one_div]; push_cast; rfl
  rw [hterm, (hasSum_add_one_sq_mul_pow hw_norm).tsum_eq,
    show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  change (1 - w) ^ 4 * ((1 + w) / (1 - w) ^ 3) = _; field_simp [h1w]; dsimp [w]; ring

end ArithmeticFunction
