module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import TauCeti.NumberTheory.Height.Evaluation
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# `p`-Adic Factorial Valuations, Hasse–Schmidt Divided Powers, and Adelic Jet Radii

Let $K$ be a number field (or, in the purely algebraic and local analytic parts below, a
commutative ring) and let $\widehat{\mathcal{F}}$ be a formal leaf of an algebraic foliation or
polynomial evaluation tower. When jet coordinates of order $i$ are expressed via unnormalized
iterated Lie derivatives $D^i / i!$, rational primes $p$ in the bad-reduction locus introduce
factorial denominators governed by Legendre's base-$p$ digit-sum formula for $v_p(i!)$, limiting
the $p$-adic radius of convergence of integrated formal differential equations to $p^{-1/(p-1)}$.
By contrast, polynomial jet evaluations defined via Hasse–Schmidt divided-power Taylor shifts
introduce zero $1 / i!$ denominators and preserve integrality over $\mathbb{Z}$ and $\mathcal{O}_K$.

This module formalizes Legendre's exact $p$-adic factorial valuation identity, Bost's differential
operator jet penalty bound and its asymptotic sharpness along prime powers $n = p^m$, univariate
and multivariate Hasse–Schmidt divided-power Taylor shift coefficients and their integrality and
binomial expansions, ultrametric Gauss polydisk bounds and archimedean Cauchy polydisk bounds, and
$S$-adelic formal leaf convergence radii (`Arakelov.JetFiltrationSlope.AdelicJetRadius`) coupled
with global number-field polynomial jet height estimates via `Height.logHeight₁_aeval_le`.

## Main declarations

* `sub_one_mul_padicValNat_factorial_add_digits_sum`, `padicValNat_factorial_prime_pow`,
  `padicValNat_factorial_prime_pow_eq_geom_sum`, `padicValNat_factorial_add_le`: Legendre's exact
  base-$p$ digit-sum formula for $v_p(n!)$, Kummer superadditivity, and prime-power evaluations.
* `padicFactorialPenalty`, `padicSlopePenaltyCoeff`, `padicValNat_factorial_mul_log_le`,
  `padicValNat_factorial_mul_log_lt`, `tendsto_padicValNat_factorial_prime_pow_div`,
  `tendsto_rpow_neg_padicValNat_prime_pow`: Bost's $p$-adic differential-operator factorial
  penalty bounds and prime-power sharpness of the convergence radius $p^{-1/(p-1)}$.
* `hasseSchmidtCoeff`, `factorial_smul_hasseSchmidtCoeff`, `hasseSchmidtCoeff_eq_sum_range`,
  `map_hasseSchmidtCoeff`, `isIntegral_int_hasseSchmidtCoeff`,
  `isIntegral_hasseSchmidtCoeff_ringOfIntegers`, `mvHasseSchmidtCoeff`: univariate and
  multivariate Hasse–Schmidt divided-power Taylor coefficients, Lie-derivative comparison,
  binomial expansion, and integrality over $\mathbb{Z}$ and $\mathcal{O}_K$.
* `nonarchimedean_hasseSchmidtCoeff_mul_pow_le`, `nonarchimedean_hasseSchmidtCoeff_le_one`,
  `nonarchimedean_mvHasseSchmidtCoeff_mul_prod_pow_le`, `abs_hasseSchmidtCoeff_mul_pow_le`,
  `abv_mvHasseSchmidtCoeff_mul_prod_pow_le`: ultrametric Gauss and archimedean Cauchy polydisk
  jet inequalities.
* `AdelicJetRadius`, `AdelicJetRadius.effectiveLogRadius`,
  `AdelicJetRadius.jetMorphismHeight_le_linear`,
  `AdelicJetRadius.sum_graded_jetMorphismHeight_le`, `logHeight₁_mvHasseSchmidtCoeff_le`,
  `logHeight₁_hasseSchmidtCoeff_le`, `neg_log_valuation_mvHasseSchmidtCoeff_mul_log_absNorm_le`,
  `polynomialJetRadius`, `logHeight₁_hasseSchmidtCoeff_le_polynomialJetRadius`: $S$-adelic formal
  leaf radii and number-field polynomial jet height and finite-place order bounds.

Cites Jean-Benoît Bost (2001), *Algebraic leaves of algebraic foliations over number fields*,
Publications Mathématiques de l'IHÉS **93**, 161–221 (§4.1.3, §4.2.1–§4.2.3, Lemma 4.11), and
Enrico Bombieri and Walter Gubler (2006), *Heights in Diophantine Geometry*, Cambridge University
Press (§1.5–§1.6),

* `\label{thm:pjr-legendre-factorial}`: `digitSum_pos_of_pos`, `digitSum_mul_prime`,
  `digitSum_mul_prime_pow`, `digitSum_prime_pow`, `sub_one_mul_padicValNat_factorial_eq_sub`,
  `sub_one_mul_padicValNat_factorial_add_digits_sum`,
  `sub_one_mul_padicValNat_factorial_add_digits_sum_fact`, `padicValNat_factorial_eq_sum_Ico`,
  `padicValNat_choose_add_factorial`, `padicValNat_factorial_add_le`.
* `\label{def:pjr-padic-penalty}` and `\label{thm:pjr-bost-lemma-4-11}`:
  `padicFactorialPenalty`, `padicSlopePenaltyCoeff`, `padicFactorialPenalty_nonneg`,
  `padicSlopePenaltyCoeff_pos`, `padicFactorialPenalty_add_le`,
  `padicValNat_factorial_eq_div_sub_digits`, `padicValNat_factorial_le_div`,
  `padicValNat_factorial_lt_div`, `padicValNat_factorial_mul_log_le`,
  `padicValNat_factorial_mul_log_lt`, `padicFactorialPenalty_le`, `padicFactorialPenalty_lt`.
* `\label{thm:pjr-prime-power-sharpness}` and `\label{ex:pjr-small-factorials}`:
  `padicValNat_factorial_prime_pow_mul_sub_one`, `padicValNat_factorial_prime_pow`,
  `padicValNat_factorial_prime_pow_eq_geom_sum`, `padicValNat_factorial_prime_pow_div_eq`,
  `tendsto_padicValNat_factorial_prime_pow_div`, `tendsto_padicFactorialPenalty_prime_pow_div`,
  `tendsto_rpow_neg_padicValNat_prime_pow`, `padicValNat_factorial_two_four`,
  `padicValNat_factorial_three_three`, `padicValNat_factorial_two_eight`.
* `\label{def:pjr-hasse-schmidt-coeff}`, `\label{thm:pjr-hasse-schmidt-derivative}`, and
  `\label{thm:pjr-hasse-schmidt-integrality}`: `hasseSchmidtCoeff`,
  `hasseSchmidtCoeff_eq_taylor_coeff`, `hasseSchmidtCoeff_eq_eval_hasseDeriv`,
  `hasseSchmidtCoeff_eq_zero_of_natDegree_lt`, `hasseSchmidtCoeff_mul`,
  `factorial_smul_hasseSchmidtCoeff`, `hasseSchmidtCoeff_eq_inv_factorial_mul_iterate_derivative`,
  `hasseSchmidtCoeff_eq_sum_range`, `hasseSchmidtCoeff_eq_sum_support`,
  `eval_add_eq_sum_hasseSchmidtCoeff`, `map_hasseSchmidtCoeff`, `isIntegral_int_hasseSchmidtCoeff`,
  `ringOfIntegers_hasseSchmidtCoeff_coe`, `isIntegral_hasseSchmidtCoeff_ringOfIntegers`,
  `mvHasseSchmidtCoeff`, `mvHasseSchmidtCoeff_eq_eval_hasseDeriv`,
  `factorial_smul_mvHasseSchmidtCoeff_single`, `map_mvHasseSchmidtCoeff`,
  `mvHasseSchmidtCoeff_single_toMvPolynomial`.
* `\label{thm:pjr-nonarchimedean-polydisk}` and `\label{thm:pjr-archimedean-cauchy}`:
  `nonarchimedean_hasseSchmidtCoeff_mul_pow_le_sup'`, `iSup_le_natDegree_eq_sup'`,
  `nonarchimedean_hasseSchmidtCoeff_mul_pow_le`, `nonarchimedean_hasseSchmidtCoeff_le_one`,
  `nonarchimedean_hasseSchmidtCoeff_int_le_one`, `nonarchimedean_log_hasseSchmidtCoeff_nonpos`,
  `nonarchimedean_mvHasseSchmidtCoeff_mul_prod_pow_le`, `abv_hasseSchmidtCoeff_mul_pow_le`,
  `abs_hasseSchmidtCoeff_mul_pow_le`, `abs_hasseSchmidtCoeff_le_div_pow`,
  `log_abs_hasseSchmidtCoeff_le`, `abv_mvHasseSchmidtCoeff_mul_prod_pow_le`.
* `\label{def:pjr-adelic-jet-radius}`, `\label{thm:pjr-adelic-jet-height-linear}`, and
  `\label{thm:pjr-number-field-jet-height}`: `AdelicJetRadius`,
  `AdelicJetRadius.badPrimeSlopePenalty`, `AdelicJetRadius.exactBadPrimePenalty`,
  `AdelicJetRadius.effectiveLogRadius`, `AdelicJetRadius.exactJetHeightBound`,
  `AdelicJetRadius.linearJetHeightBound`, `AdelicJetRadius.dividedPower`,
  `AdelicJetRadius.badPrimeSlopePenalty_eq_sum_coeff`,
  `AdelicJetRadius.badPrimeSlopePenalty_nonneg`,
  `AdelicJetRadius.badPrimeSlopePenalty_pos_of_nonempty`,
  `AdelicJetRadius.exactBadPrimePenalty_le_mul_badPrimeSlopePenalty`,
  `AdelicJetRadius.exactBadPrimePenalty_lt_mul_badPrimeSlopePenalty`,
  `AdelicJetRadius.exactJetHeightBound_le_linearJetHeightBound`,
  `AdelicJetRadius.jetMorphismHeight_le_linear`,
  `AdelicJetRadius.sum_graded_jetMorphismHeight_le`, `sum_abs_coeff_hasseDeriv_le`,
  `logHeight₁_mvHasseSchmidtCoeff_le_raw`, `logHeight₁_mvHasseSchmidtCoeff_le`,
  `logHeight₁_hasseSchmidtCoeff_le`, `neg_log_valuation_mvHasseSchmidtCoeff_mul_log_absNorm_le`,
  `polynomialJetRadius`, `logHeight₁_hasseSchmidtCoeff_le_polynomialJetRadius`,
  `unitDividedPowerJetRadius`, `dyadicRamifiedJetRadius`, `ground_adelicJetRadius_properties`.
-/

@[expose] public section

open Finset Filter NumberField Polynomial

namespace Arakelov.JetFiltrationSlope

/-! ### Section 1: Base-`p` Digit Sums and Legendre's Exact `p`-Adic Factorial Valuation -/

section LegendrePadicFactorial

/-- Every positive integer `n ≥ 1` has base-`p` digit sum at least `1` for any prime `p`, since its
most significant base-`p` digit is nonzero. -/
theorem digitSum_pos_of_pos {p n : ℕ} (_hp : p.Prime) (hn : 1 ≤ n) :
    1 ≤ (Nat.digits p n).sum := by
  have hn0 : n ≠ 0 := by omega
  have hnil : Nat.digits p n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
  have hmem : (Nat.digits p n).getLast hnil ∈ Nat.digits p n := List.getLast_mem hnil
  have hlast : 1 ≤ (Nat.digits p n).getLast hnil :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hn0)
  exact le_trans hlast (List.le_sum_of_mem hmem)

/-- Multiplying `a` by a prime `p` shifts its base-`p` digits and preserves the digit sum. -/
theorem digitSum_mul_prime {p a : ℕ} (hp : p.Prime) :
    (Nat.digits p (p * a)).sum = (Nat.digits p a).sum := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hpos : 0 < p * a := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero ha)
    rw [Nat.digits_of_two_le_of_pos hp.two_le hpos]
    rw [Nat.mul_mod_right, Nat.mul_div_right a hp.pos, List.sum_cons, zero_add]

/-- Multiplying `a` by any prime power `p ^ m` preserves its base-`p` digit sum. -/
theorem digitSum_mul_prime_pow {p a : ℕ} (hp : p.Prime) (m : ℕ) :
    (Nat.digits p (a * p ^ m)).sum = (Nat.digits p a).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : a * p ^ (m + 1) = p * (a * p ^ m) := by ring
    rw [hmul, digitSum_mul_prime hp, ih]

/-- For every prime `p` and exponent `m : ℕ`, the base-`p` digit sum of `p ^ m` is `1`. -/
theorem digitSum_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (Nat.digits p (p ^ m)).sum = 1 := by
  have h1 : p ^ m = 1 * p ^ m := (one_mul (p ^ m)).symm
  rw [h1, digitSum_mul_prime_pow hp m]
  rw [Nat.digits_of_lt p 1 one_ne_zero hp.one_lt, List.sum_singleton]

/-- **Legendre's `p`-adic factorial valuation identity (subtraction form):**
`(p - 1) * padicValNat p n! = n - (Nat.digits p n).sum`. -/
theorem sub_one_mul_padicValNat_factorial_eq_sub {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum := by
  rw [Nat.padicValNat_def]
  exact hp.sub_one_mul_multiplicity_factorial

/-- **Legendre's exact `p`-adic factorial valuation identity:**
`(p - 1) * padicValNat p n! + (Nat.digits p n).sum = n`. -/
theorem sub_one_mul_padicValNat_factorial_add_digits_sum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial + (Nat.digits p n).sum = n := by
  rw [sub_one_mul_padicValNat_factorial_eq_sub hp n]
  exact Nat.sub_add_cancel (Nat.digit_sum_le p n)

/-- Typeclass-bundled `[Fact p.Prime]` form of Legendre's exact identity. -/
theorem sub_one_mul_padicValNat_factorial_add_digits_sum_fact {p : ℕ} [hp : Fact p.Prime]
    (n : ℕ) :
    (p - 1) * padicValNat p n.factorial + (Nat.digits p n).sum = n :=
  sub_one_mul_padicValNat_factorial_add_digits_sum hp.out n

/-- Quotient-sum form of Legendre's theorem: for `Nat.log p n < b`,
`padicValNat p n! = ∑ k ∈ Finset.Ico 1 b, n / p ^ k`. -/
theorem padicValNat_factorial_eq_sum_Ico {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) :
    padicValNat p n.factorial = ∑ k ∈ Finset.Ico 1 b, n / p ^ k := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_factorial hb

/-- Exact `p`-adic valuation balance for binomial coefficients (`i ≤ m`):
`v_p(m.choose i) + v_p(i!) + v_p((m - i)!) = v_p(m!)`. -/
theorem padicValNat_choose_add_factorial {p m i : ℕ} (hp : p.Prime) (hi : i ≤ m) :
    padicValNat p (Nat.choose m i) + padicValNat p i.factorial +
      padicValNat p (m - i).factorial = padicValNat p m.factorial := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hmul : Nat.choose m i * i.factorial * (m - i).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have hc0 : Nat.choose m i ≠ 0 := (Nat.choose_pos hi).ne'
  have hi0 : i.factorial ≠ 0 := Nat.factorial_ne_zero i
  have hmi0 : (m - i).factorial ≠ 0 := Nat.factorial_ne_zero (m - i)
  have hci0 : Nat.choose m i * i.factorial ≠ 0 := mul_ne_zero hc0 hi0
  simp only [Nat.padicValNat_def]
  rw [← hmul, Nat.multiplicity_mul hci0 hmi0, Nat.multiplicity_mul hc0 hi0]

/-- Superadditivity of the `p`-adic factorial valuation:
`v_p(m!) + v_p(n!) ≤ v_p((m + n)!)`. -/
theorem padicValNat_factorial_add_le {p m n : ℕ} (hp : p.Prime) :
    padicValNat p m.factorial + padicValNat p n.factorial ≤
      padicValNat p (m + n).factorial := by
  have hbal := padicValNat_choose_add_factorial hp (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at hbal
  omega

/-- **Exact prime-power Legendre evaluation (multiplicative form):**
`padicValNat p ((p ^ m)!) * (p - 1) = p ^ m - 1`. -/
theorem padicValNat_factorial_prime_pow_mul_sub_one {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p ((p ^ m).factorial) * (p - 1) = p ^ m - 1 := by
  rw [mul_comm, sub_one_mul_padicValNat_factorial_eq_sub hp (p ^ m), digitSum_prime_pow hp m]

/-- **Exact prime-power Legendre evaluation (quotient form):**
`padicValNat p ((p ^ m)!) = (p ^ m - 1) / (p - 1)`. -/
theorem padicValNat_factorial_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p ((p ^ m).factorial) = (p ^ m - 1) / (p - 1) := by
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← padicValNat_factorial_prime_pow_mul_sub_one hp m]
  exact (Nat.mul_div_cancel _ hsub).symm

/-- Geometric-series evaluation of `padicValNat p ((p ^ m)!)`:
`padicValNat p ((p ^ m)!) = ∑ k ∈ Finset.range m, p ^ k`. -/
theorem padicValNat_factorial_prime_pow_eq_geom_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p ((p ^ m).factorial) = ∑ k ∈ Finset.range m, p ^ k := by
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hgeom : ∀ k, (∑ j ∈ Finset.range k, p ^ j) * (p - 1) = p ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have h2 : p ^ k * (p - 1) = p ^ k * p - p ^ k := Nat.mul_sub_one (p ^ k) p
      have h3 : p ^ k ≤ p ^ k * p := Nat.le_mul_of_pos_right (p ^ k) hp.pos
      omega
  have hleg := padicValNat_factorial_prime_pow_mul_sub_one hp m
  exact Nat.eq_of_mul_eq_mul_right hsub (hleg.trans (hgeom m).symm)

/-- Explicit `2`-adic sanity check at `n = 4 = 2 ^ 2`: `v₂(4!) = v₂(24) = 3`. -/
theorem padicValNat_factorial_two_four : padicValNat 2 (Nat.factorial 4) = 3 := by
  rw [show Nat.factorial 4 = Nat.factorial (2 ^ 2) from rfl]
  rw [padicValNat_factorial_prime_pow Nat.prime_two 2]
  norm_num

/-- Explicit `3`-adic sanity check at `n = 3 = 3 ^ 1`: `v₃(3!) = v₃(6) = 1`. -/
theorem padicValNat_factorial_three_three : padicValNat 3 (Nat.factorial 3) = 1 := by
  rw [show Nat.factorial 3 = Nat.factorial (3 ^ 1) from rfl]
  rw [padicValNat_factorial_prime_pow Nat.prime_three 1]
  norm_num

/-- Explicit `2`-adic sanity check at `n = 8 = 2 ^ 3`: `v₂(8!) = 7`. -/
theorem padicValNat_factorial_two_eight : padicValNat 2 (Nat.factorial 8) = 7 := by
  rw [show Nat.factorial 8 = Nat.factorial (2 ^ 3) from rfl]
  rw [padicValNat_factorial_prime_pow Nat.prime_two 3]
  norm_num

end LegendrePadicFactorial

/-! ### Section 2: Bost's Lemma 4.11 Jet Penalty Bound & Sharpness of Radius `p ^ (-1 / (p - 1))` -/

section BostPadicPenalty

/-- Exact logarithmic `p`-adic denominator penalty `v_p(n!) * log p` at jet order `n`. -/
noncomputable def padicFactorialPenalty (p n : ℕ) : ℝ :=
  (padicValNat p n.factorial : ℝ) * Real.log p

/-- Linear `p`-adic jet slope penalty `(log p) / (p - 1)` for formal differential leaves. -/
noncomputable def padicSlopePenaltyCoeff (p : ℕ) : ℝ := Real.log p / ((p : ℝ) - 1)

@[simp] theorem padicFactorialPenalty_zero (p : ℕ) : padicFactorialPenalty p 0 = 0 := by
  simp [padicFactorialPenalty, Nat.padicValNat_def]

@[simp] theorem padicFactorialPenalty_one (p : ℕ) : padicFactorialPenalty p 1 = 0 := by
  simp [padicFactorialPenalty, Nat.padicValNat_def]

@[simp] theorem padicSlopePenaltyCoeff_zero : padicSlopePenaltyCoeff 0 = 0 := by
  simp [padicSlopePenaltyCoeff]

@[simp] theorem padicSlopePenaltyCoeff_one : padicSlopePenaltyCoeff 1 = 0 := by
  simp [padicSlopePenaltyCoeff]

/-- `padicFactorialPenalty p n` is nonnegative for all `p, n : ℕ`. -/
theorem padicFactorialPenalty_nonneg (p n : ℕ) : 0 ≤ padicFactorialPenalty p n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- For every prime `p`, `padicSlopePenaltyCoeff p > 0`. -/
theorem padicSlopePenaltyCoeff_pos {p : ℕ} (hp : p.Prime) : 0 < padicSlopePenaltyCoeff p := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact div_pos (Real.log_pos hp1) (sub_pos.mpr hp1)

/-- Superadditivity of `padicFactorialPenalty` across jet orders `m` and `n`. -/
theorem padicFactorialPenalty_add_le {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    padicFactorialPenalty p m + padicFactorialPenalty p n ≤ padicFactorialPenalty p (m + n) := by
  simp only [padicFactorialPenalty, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast padicValNat_factorial_add_le hp)
    (Real.log_natCast_nonneg p)

/-- Real-valued Legendre identity `(padicValNat p n! : ℝ) = (n - s_p(n)) / (p - 1)`. -/
theorem padicValNat_factorial_eq_div_sub_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p n.factorial : ℝ) = ((n : ℝ) - ((Nat.digits p n).sum : ℝ)) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcast : (((p - 1 : ℕ) : ℝ) * (padicValNat p n.factorial : ℝ)) +
      ((Nat.digits p n).sum : ℝ) = (n : ℝ) := by
    exact_mod_cast sub_one_mul_padicValNat_factorial_add_digits_sum hp n
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hcast
  rw [eq_div_iff (sub_ne_zero.mpr hp1.ne')]
  linarith

/-- **Bost's `p`-adic factorial valuation upper bound:** `(padicValNat p n! : ℝ) ≤ n / (p - 1)`. -/
theorem padicValNat_factorial_le_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  rw [padicValNat_factorial_eq_div_sub_digits hp n]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hdig : (0 : ℝ) ≤ ((Nat.digits p n).sum : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hp1).le

/-- **Strict `p`-adic factorial valuation bound for `n ≥ 1`:**
`(padicValNat p n! : ℝ) < n / (p - 1)` because `1 ≤ (Nat.digits p n).sum`. -/
theorem padicValNat_factorial_lt_div {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (padicValNat p n.factorial : ℝ) < (n : ℝ) / ((p : ℝ) - 1) := by
  rw [padicValNat_factorial_eq_div_sub_digits hp n]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hdig : (1 : ℝ) ≤ ((Nat.digits p n).sum : ℝ) := by exact_mod_cast digitSum_pos_of_pos hp hn
  exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hp1)

/-- **Bost's Lemma 4.11 `p`-adic differential-operator jet penalty bound:**
`(padicValNat p n! : ℝ) * log p ≤ (n / (p - 1)) * log p`. -/
theorem padicValNat_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p n.factorial : ℝ) * Real.log p ≤ ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p :=
  mul_le_mul_of_nonneg_right (padicValNat_factorial_le_div hp n) (Real.log_natCast_nonneg p)

/-- **Strict Bost Lemma 4.11 bound for `n ≥ 1`:**
`(padicValNat p n! : ℝ) * log p < (n / (p - 1)) * log p`. -/
theorem padicValNat_factorial_mul_log_lt {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (padicValNat p n.factorial : ℝ) * Real.log p < ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact mul_lt_mul_of_pos_right (padicValNat_factorial_lt_div hp hn) (Real.log_pos hp1)

/-- Linear upper bound `padicFactorialPenalty p n ≤ n * padicSlopePenaltyCoeff p`. -/
theorem padicFactorialPenalty_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicFactorialPenalty p n ≤ (n : ℝ) * padicSlopePenaltyCoeff p := by
  rw [padicFactorialPenalty]
  refine (padicValNat_factorial_mul_log_le hp n).trans_eq ?_
  rw [padicSlopePenaltyCoeff]
  ring

/-- Strict linear upper bound `padicFactorialPenalty p n < n * padicSlopePenaltyCoeff p` (`n ≥ 1`).
-/
theorem padicFactorialPenalty_lt {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    padicFactorialPenalty p n < (n : ℝ) * padicSlopePenaltyCoeff p := by
  have hlt := padicValNat_factorial_mul_log_lt hp hn
  have heq : ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p = (n : ℝ) * padicSlopePenaltyCoeff p := by
    rw [padicSlopePenaltyCoeff]
    ring
  rwa [← padicFactorialPenalty, heq] at hlt

/-- Exact normalized valuation ratio `(padicValNat p ((p ^ m)!) : ℝ) / p ^ m`. -/
theorem padicValNat_factorial_prime_pow_div_eq {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (padicValNat p ((p ^ m).factorial) : ℝ) / ((p ^ m : ℕ) : ℝ) =
      (1 - ((p : ℝ)⁻¹) ^ m) / ((p : ℝ) - 1) := by
  rw [padicValNat_factorial_eq_div_sub_digits hp (p ^ m), digitSum_prime_pow hp m]
  rw [Nat.cast_pow, Nat.cast_one, div_right_comm]
  have hpm0 : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hp.ne_zero)
  congr 1
  rw [sub_div, div_self hpm0, inv_pow, one_div]

/-- **Asymptotic sharpness of Legendre's slope at prime powers `n = p ^ m`:**
`(padicValNat p ((p ^ m)!) : ℝ) / p ^ m → 1 / (p - 1)` as `m → ∞`. -/
theorem tendsto_padicValNat_factorial_prime_pow_div {p : ℕ} (hp : p.Prime) :
    Tendsto (fun m : ℕ ↦ (padicValNat p ((p ^ m).factorial) : ℝ) / ((p ^ m : ℕ) : ℝ))
      atTop (nhds (1 / ((p : ℝ) - 1))) := by
  have hfun : (fun m : ℕ ↦ (padicValNat p ((p ^ m).factorial) : ℝ) / ((p ^ m : ℕ) : ℝ)) =
      fun m : ℕ ↦ (1 - ((p : ℝ)⁻¹) ^ m) / ((p : ℝ) - 1) :=
    funext (padicValNat_factorial_prime_pow_div_eq hp)
  rw [hfun]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow : Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hp1.le))
      (inv_lt_one_of_one_lt₀ hp1)
  have hnum : Tendsto (fun m : ℕ ↦ 1 - ((p : ℝ)⁻¹) ^ m) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow
  exact hnum.div_const ((p : ℝ) - 1)

/-- **Asymptotic sharpness of Bost's `p`-adic penalty slope** along `n = p ^ m`. -/
theorem tendsto_padicFactorialPenalty_prime_pow_div {p : ℕ} (hp : p.Prime) :
    Tendsto (fun m : ℕ ↦ padicFactorialPenalty p (p ^ m) / ((p ^ m : ℕ) : ℝ))
      atTop (nhds (padicSlopePenaltyCoeff p)) := by
  have hfun : (fun m : ℕ ↦ padicFactorialPenalty p (p ^ m) / ((p ^ m : ℕ) : ℝ)) =
      fun m : ℕ ↦ ((padicValNat p ((p ^ m).factorial) : ℝ) / ((p ^ m : ℕ) : ℝ)) * Real.log p :=
    funext fun _ ↦ by rw [padicFactorialPenalty, mul_div_right_comm]
  rw [hfun, show padicSlopePenaltyCoeff p = (1 / ((p : ℝ) - 1)) * Real.log p by
    rw [padicSlopePenaltyCoeff, one_div_mul_eq_div]]
  exact (tendsto_padicValNat_factorial_prime_pow_div hp).mul_const (Real.log p)

/-- **Sharpness of the `p`-adic differential convergence radius `p ^ (-1 / (p - 1))`:** along
`n = p ^ m`, `p ^ (-v_p((p ^ m)!) / p ^ m) → p ^ (-1 / (p - 1))`. -/
theorem tendsto_rpow_neg_padicValNat_prime_pow {p : ℕ} (hp : p.Prime) :
    Tendsto
      (fun m : ℕ ↦ (p : ℝ) ^ (-((padicValNat p ((p ^ m).factorial) : ℝ) / ((p ^ m : ℕ) : ℝ))))
      atTop (nhds ((p : ℝ) ^ (-(1 / ((p : ℝ) - 1))))) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  exact (Real.continuous_const_rpow hp0.ne').continuousAt.tendsto.comp
    (tendsto_padicValNat_factorial_prime_pow_div hp).neg

end BostPadicPenalty

/-! ### Section 3: Hasse–Schmidt Divided-Power Taylor Coefficients & Integrality -/

section HasseSchmidtTaylor

variable {R : Type*} [CommRing R]

/-- The `i`-th **Hasse–Schmidt divided-power Taylor shift coefficient** of `P ∈ R[X]` at `x₀ ∈ R`,
defined as `(P.comp (X + C x₀)).coeff i` without division by `i!`. -/
noncomputable def hasseSchmidtCoeff (P : Polynomial R) (x₀ : R) (i : ℕ) : R :=
  (P.comp (Polynomial.X + Polynomial.C x₀)).coeff i

/-- `hasseSchmidtCoeff P x₀ i` agrees definitionally with `(Polynomial.taylor x₀ P).coeff i`. -/
theorem hasseSchmidtCoeff_eq_taylor_coeff (P : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff P x₀ i = (Polynomial.taylor x₀ P).coeff i := rfl

/-- `hasseSchmidtCoeff P x₀ i` equals `(Polynomial.hasseDeriv i P).eval x₀`. -/
theorem hasseSchmidtCoeff_eq_eval_hasseDeriv (P : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff P x₀ i = (Polynomial.hasseDeriv i P).eval x₀ :=
  Polynomial.taylor_coeff x₀ P i

@[simp] theorem hasseSchmidtCoeff_zero (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff (0 : Polynomial R) x₀ i = 0 := by simp [hasseSchmidtCoeff]

@[simp] theorem hasseSchmidtCoeff_zero_order (P : Polynomial R) (x₀ : R) :
    hasseSchmidtCoeff P x₀ 0 = P.eval x₀ := Polynomial.taylor_coeff_zero x₀ P

@[simp] theorem hasseSchmidtCoeff_one_order (P : Polynomial R) (x₀ : R) :
    hasseSchmidtCoeff P x₀ 1 = P.derivative.eval x₀ := Polynomial.taylor_coeff_one x₀ P

@[simp] theorem hasseSchmidtCoeff_at_zero (P : Polynomial R) (i : ℕ) :
    hasseSchmidtCoeff P 0 i = P.coeff i := by simp [hasseSchmidtCoeff]

@[simp] theorem hasseSchmidtCoeff_add (P Q : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff (P + Q) x₀ i = hasseSchmidtCoeff P x₀ i + hasseSchmidtCoeff Q x₀ i := by
  simp [hasseSchmidtCoeff, Polynomial.add_comp]

@[simp] theorem hasseSchmidtCoeff_neg (P : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff (-P) x₀ i = -hasseSchmidtCoeff P x₀ i := by
  simp [hasseSchmidtCoeff, Polynomial.neg_comp]

@[simp] theorem hasseSchmidtCoeff_sub (P Q : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff (P - Q) x₀ i = hasseSchmidtCoeff P x₀ i - hasseSchmidtCoeff Q x₀ i := by
  simp [hasseSchmidtCoeff, Polynomial.sub_comp]

@[simp] theorem hasseSchmidtCoeff_smul (c : R) (P : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff (c • P) x₀ i = c * hasseSchmidtCoeff P x₀ i := by
  simp [hasseSchmidtCoeff, Polynomial.smul_eq_C_mul]

/-- Vanishing above `P.natDegree`: for `P.natDegree < i`, `hasseSchmidtCoeff P x₀ i = 0`. -/
theorem hasseSchmidtCoeff_eq_zero_of_natDegree_lt {P : Polynomial R} (x₀ : R) {i : ℕ}
    (hi : P.natDegree < i) : hasseSchmidtCoeff P x₀ i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_taylor P x₀).trans_lt hi)

/-- Divided-power Leibniz / Cauchy product rule for `hasseSchmidtCoeff` (free of `i!` factors). -/
theorem hasseSchmidtCoeff_mul (P Q : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff (P * Q) x₀ i =
      ∑ pq ∈ Finset.antidiagonal i, hasseSchmidtCoeff P x₀ pq.1 * hasseSchmidtCoeff Q x₀ pq.2 := by
  simp only [hasseSchmidtCoeff_eq_taylor_coeff, Polynomial.taylor_mul, Polynomial.coeff_mul]

/-- **Bridge between Hasse–Schmidt divided powers and iterated Lie derivatives:**
`i! • hasseSchmidtCoeff P x₀ i = (Polynomial.derivative^[i] P).eval x₀`. -/
theorem factorial_smul_hasseSchmidtCoeff (P : Polynomial R) (x₀ : R) (i : ℕ) :
    i.factorial • hasseSchmidtCoeff P x₀ i = (Polynomial.derivative^[i] P).eval x₀ := by
  rw [hasseSchmidtCoeff_eq_eval_hasseDeriv, ← Polynomial.eval_smul]
  rw [← LinearMap.smul_apply, congr_fun (Polynomial.factorial_smul_hasseDeriv (R := R) i) P]

/-- Over a characteristic-zero field `K`, `hasseSchmidtCoeff P x₀ i` equals `(i!)⁻¹` times
`(Polynomial.derivative^[i] P).eval x₀`. -/
theorem hasseSchmidtCoeff_eq_inv_factorial_mul_iterate_derivative {K : Type*} [Field K]
    [CharZero K] (P : Polynomial K) (x₀ : K) (i : ℕ) :
    hasseSchmidtCoeff P x₀ i = (i.factorial : K)⁻¹ * (Polynomial.derivative^[i] P).eval x₀ := by
  have hfac : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hsmul := factorial_smul_hasseSchmidtCoeff P x₀ i
  rw [nsmul_eq_mul] at hsmul
  rw [← hsmul, inv_mul_cancel_left₀ hfac]

/-- **Explicit binomial expansion (`Finset.range` form):**
`hasseSchmidtCoeff P x₀ i = ∑ m ∈ range (P.natDegree + 1), P.coeff m * (m.choose i) * x₀ ^ (m - i)`.
-/
theorem hasseSchmidtCoeff_eq_sum_range (P : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff P x₀ i =
      ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (Nat.choose m i : R) * x₀ ^ (m - i) := by
  rw [hasseSchmidtCoeff_eq_eval_hasseDeriv, Polynomial.hasseDeriv_apply]
  rw [Polynomial.sum_over_range' P _ (P.natDegree + 1) (Nat.lt_succ_self P.natDegree)]
  · rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    ring
  · intro _
    simp

/-- **Explicit binomial expansion (`support` form):**
`hasseSchmidtCoeff P x₀ i = ∑ m ∈ P.support, P.coeff m * (m.choose i) * x₀ ^ (m - i)`. -/
theorem hasseSchmidtCoeff_eq_sum_support (P : Polynomial R) (x₀ : R) (i : ℕ) :
    hasseSchmidtCoeff P x₀ i =
      ∑ m ∈ P.support, P.coeff m * (Nat.choose m i : R) * x₀ ^ (m - i) := by
  rw [hasseSchmidtCoeff_eq_eval_hasseDeriv, Polynomial.hasseDeriv_apply, Polynomial.sum_def]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  ring

/-- Exact finite Taylor expansion reconstructing `P(x₀ + h)` from `hasseSchmidtCoeff P x₀ i`. -/
theorem eval_add_eq_sum_hasseSchmidtCoeff (P : Polynomial R) (x₀ h : R) :
    P.eval (x₀ + h) =
      ∑ i ∈ Finset.range (P.natDegree + 1), hasseSchmidtCoeff P x₀ i * h ^ i := by
  rw [add_comm x₀ h, ← Polynomial.taylor_eval x₀ P h]
  rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_taylor]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hasseSchmidtCoeff_eq_taylor_coeff]

/-- Ring-homomorphism functoriality of `hasseSchmidtCoeff`: commuting with arbitrary ring maps
`f : R →+* S` shows that `hasseSchmidtCoeff` introduces zero rational denominators. -/
theorem map_hasseSchmidtCoeff {S : Type*} [CommRing S] (f : R →+* S) (P : Polynomial R)
    (x₀ : R) (i : ℕ) :
    f (hasseSchmidtCoeff P x₀ i) = hasseSchmidtCoeff (P.map f) (f x₀) i := by
  simp only [hasseSchmidtCoeff_eq_taylor_coeff, ← Polynomial.coeff_map, Polynomial.map_taylor]

/-- **Integrality over `ℤ`:** for `P : Polynomial ℤ` and `x₀` integral over `ℤ`, every jet
coefficient `hasseSchmidtCoeff (P.map (algebraMap ℤ K)) x₀ i` is integral over `ℤ`. -/
theorem isIntegral_int_hasseSchmidtCoeff {K : Type*} [CommRing K] (P : Polynomial ℤ)
    {x₀ : K} (hx₀ : IsIntegral ℤ x₀) (i : ℕ) :
    IsIntegral ℤ (hasseSchmidtCoeff (P.map (algebraMap ℤ K)) x₀ i) := by
  rw [hasseSchmidtCoeff_eq_sum_range]
  refine IsIntegral.sum _ fun m _ ↦ ?_
  rw [Polynomial.coeff_map]
  have hc : IsIntegral ℤ (algebraMap ℤ K (P.coeff m)) := isIntegral_algebraMap
  have hch : IsIntegral ℤ ((Nat.choose m i : ℕ) : K) := by
    rw [← map_natCast (algebraMap ℤ K)]
    exact isIntegral_algebraMap
  exact (hc.mul hch).mul (hx₀.pow (m - i))

/-- **Integrality over `𝓞 K` (coercion compatibility):** for a field `K`, `P : Polynomial (𝓞 K)`,
and `x₀ : 𝓞 K`, coercing `hasseSchmidtCoeff P x₀ i` into `K` equals the `K`-jet coefficient of `P`
at `x₀` with zero `1 / i!` denominators. -/
theorem ringOfIntegers_hasseSchmidtCoeff_coe {K : Type*} [Field K]
    (P : Polynomial (𝓞 K)) (x₀ : 𝓞 K) (i : ℕ) :
    ((hasseSchmidtCoeff P x₀ i : 𝓞 K) : K) =
      hasseSchmidtCoeff (P.map (algebraMap (𝓞 K) K)) (x₀ : K) i :=
  map_hasseSchmidtCoeff (algebraMap (𝓞 K) K) P x₀ i

/-- **Integrality over `𝓞 K`:** for a field `K`, `P : Polynomial (𝓞 K)`, and `x₀ : 𝓞 K`,
`hasseSchmidtCoeff (P.map (algebraMap (𝓞 K) K)) (x₀ : K) i` is integral over `ℤ`. -/
theorem isIntegral_hasseSchmidtCoeff_ringOfIntegers {K : Type*} [Field K]
    (P : Polynomial (𝓞 K)) (x₀ : 𝓞 K) (i : ℕ) :
    IsIntegral ℤ (hasseSchmidtCoeff (P.map (algebraMap (𝓞 K) K)) (x₀ : K) i) := by
  rw [← ringOfIntegers_hasseSchmidtCoeff_coe P x₀ i]
  exact NumberField.RingOfIntegers.isIntegral_coe (hasseSchmidtCoeff P x₀ i)

/-- The multi-index `α`-th **multivariate Hasse–Schmidt divided-power Taylor shift coefficient** of
`P : MvPolynomial ι R` at `x₀ : ι → R`. -/
noncomputable def mvHasseSchmidtCoeff {ι : Type*} (P : MvPolynomial ι R) (x₀ : ι → R)
    (α : ι →₀ ℕ) : R := (MvPolynomial.taylor x₀ P).coeff α

/-- `mvHasseSchmidtCoeff P x₀ α` equals `MvPolynomial.eval x₀ (MvPolynomial.hasseDeriv α P)`. -/
theorem mvHasseSchmidtCoeff_eq_eval_hasseDeriv {ι : Type*} (P : MvPolynomial ι R) (x₀ : ι → R)
    (α : ι →₀ ℕ) :
    mvHasseSchmidtCoeff P x₀ α = MvPolynomial.eval x₀ (MvPolynomial.hasseDeriv α P) :=
  MvPolynomial.coeff_taylor x₀ α P

@[simp] theorem mvHasseSchmidtCoeff_zero {ι : Type*} (x₀ : ι → R) (α : ι →₀ ℕ) :
    mvHasseSchmidtCoeff (0 : MvPolynomial ι R) x₀ α = 0 := by simp [mvHasseSchmidtCoeff]

@[simp] theorem mvHasseSchmidtCoeff_zero_index {ι : Type*} (P : MvPolynomial ι R) (x₀ : ι → R) :
    mvHasseSchmidtCoeff P x₀ 0 = MvPolynomial.eval x₀ P := by
  rw [mvHasseSchmidtCoeff_eq_eval_hasseDeriv, MvPolynomial.hasseDeriv_zero, LinearMap.id_apply]

/-- Directional bridge between multivariate Hasse–Schmidt coefficients and iterated partial
derivatives: `k! • mvHasseSchmidtCoeff P x₀ (single j k) = eval x₀ ((pderiv j)^[k] P)`. -/
theorem factorial_smul_mvHasseSchmidtCoeff_single {ι : Type*} (P : MvPolynomial ι R) (x₀ : ι → R)
    (j : ι) (k : ℕ) :
    k.factorial • mvHasseSchmidtCoeff P x₀ (Finsupp.single j k) =
      MvPolynomial.eval x₀ ((MvPolynomial.pderiv j)^[k] P) := by
  rw [mvHasseSchmidtCoeff_eq_eval_hasseDeriv]
  rw [← MvPolynomial.factorial_smul_hasseDeriv_single j k P, map_nsmul]

/-- Ring-homomorphism functoriality of `mvHasseSchmidtCoeff`. -/
theorem map_mvHasseSchmidtCoeff {ι S : Type*} [CommRing S] (f : R →+* S) (P : MvPolynomial ι R)
    (x₀ : ι → R) (α : ι →₀ ℕ) :
    f (mvHasseSchmidtCoeff P x₀ α) =
      mvHasseSchmidtCoeff (MvPolynomial.map f P) (f ∘ x₀) α := by
  simp only [mvHasseSchmidtCoeff_eq_eval_hasseDeriv, MvPolynomial.hasseDeriv_map]
  induction MvPolynomial.hasseDeriv α P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    rw [map_mul, map_finsuppProd]
    simp [Function.comp_apply]
  | add p q hp hq => simp [hp, hq]

/-- Compatibility of `mvHasseSchmidtCoeff` with `hasseSchmidtCoeff` along `toMvPolynomial j`. -/
theorem mvHasseSchmidtCoeff_single_toMvPolynomial {ι : Type*} (P : Polynomial R) (x₀ : ι → R)
    (j : ι) (k : ℕ) :
    mvHasseSchmidtCoeff (P.toMvPolynomial j) x₀ (Finsupp.single j k) =
      hasseSchmidtCoeff P (x₀ j) k := by
  rw [mvHasseSchmidtCoeff_eq_eval_hasseDeriv, MvPolynomial.hasseDeriv_single_toMvPolynomial]
  rw [hasseSchmidtCoeff_eq_eval_hasseDeriv, MvPolynomial.eval_toMvPolynomial]

end HasseSchmidtTaylor

/-! ### Section 4: Non-Archimedean Gauss Polydisk & Archimedean Cauchy Polydisk Jet Bounds -/

section LocalPolydiskJetBounds

private lemma nonarchimedean_term_mul_pow_le {K : Type*} [CommRing K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (c x₀ : K) (m i : ℕ) {R_v : ℝ} (hR0 : 0 ≤ R_v) :
    v (c * (Nat.choose m i : K) * x₀ ^ (m - i)) * R_v ^ i ≤ v c * (max (v x₀) R_v) ^ m := by
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [Subsingleton.elim (c * (Nat.choose m i : K) * x₀ ^ (m - i)) 0]
    rw [Subsingleton.elim c 0, v.map_zero, zero_mul, zero_mul]
  · by_cases him : i ≤ m
    · rw [v.map_mul, v.map_mul, v.map_pow]
      have hch : v (Nat.choose m i : K) ≤ 1 := hv.apply_natCast_le_one (by simp) v.map_one
      have hx : v x₀ ^ (m - i) ≤ (max (v x₀) R_v) ^ (m - i) :=
        pow_le_pow_left₀ (v.nonneg x₀) (le_max_left _ _) (m - i)
      have hr : R_v ^ i ≤ (max (v x₀) R_v) ^ i :=
        pow_le_pow_left₀ hR0 (le_max_right _ _) i
      have ha : v c * v (Nat.choose m i : K) * v x₀ ^ (m - i) ≤
          v c * (max (v x₀) R_v) ^ (m - i) :=
        mul_le_mul (mul_le_of_le_one_right (v.nonneg c) hch) hx (pow_nonneg (v.nonneg x₀) _)
          (v.nonneg c)
      calc
        v c * v (Nat.choose m i : K) * v x₀ ^ (m - i) * R_v ^ i
            ≤ v c * (max (v x₀) R_v) ^ (m - i) * (max (v x₀) R_v) ^ i :=
              mul_le_mul ha hr (pow_nonneg hR0 i)
                (mul_nonneg (v.nonneg c) (pow_nonneg (le_max_of_le_right hR0) _))
        _ = v c * (max (v x₀) R_v) ^ m := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel him]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge him), Nat.cast_zero, mul_zero, zero_mul]
      rw [v.map_zero, zero_mul]
      exact mul_nonneg (v.nonneg c) (pow_nonneg (le_max_of_le_right hR0) m)

/-- **Ultrametric non-archimedean Gauss/polydisk jet inequality (`Finset.sup'` form):** for
`R_v > 0`, `v (hasseSchmidtCoeff P x₀ i) * R_v ^ i` is at most the finite supremum over
`m ∈ range (P.natDegree + 1)` of `v (P.coeff m) * (max (v x₀) R_v) ^ m`. -/
theorem nonarchimedean_hasseSchmidtCoeff_mul_pow_le_sup' {K : Type*} [CommRing K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (P : Polynomial K) (x₀ : K) (i : ℕ)
    {R_v : ℝ} (hR : 0 < R_v) :
    v (hasseSchmidtCoeff P x₀ i) * R_v ^ i ≤
      (Finset.range (P.natDegree + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ v (P.coeff m) * (max (v x₀) R_v) ^ m) := by
  rw [hasseSchmidtCoeff_eq_sum_range]
  have hne : (Finset.range (P.natDegree + 1)).Nonempty := Finset.nonempty_range_add_one
  obtain ⟨m, hm, hle⟩ := hv.finset_image_add_of_nonempty
    (fun m ↦ P.coeff m * (Nat.choose m i : K) * x₀ ^ (m - i)) hne
  have hmul : v (∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * (Nat.choose k i : K) * x₀ ^ (k - i)) * R_v ^ i ≤
        v (P.coeff m * (Nat.choose m i : K) * x₀ ^ (m - i)) * R_v ^ i :=
    mul_le_mul_of_nonneg_right hle (pow_nonneg hR.le i)
  refine hmul.trans ?_
  refine (nonarchimedean_term_mul_pow_le hv (P.coeff m) x₀ m i hR.le).trans ?_
  exact Finset.le_sup' (fun k ↦ v (P.coeff k) * (max (v x₀) R_v) ^ k) hm

/-- On `ℝ`, the bounded conditional supremum `⨆ m ≤ P.natDegree, v (P.coeff m) * max(v x₀, R_v)^m`
equals the explicit finite maximum over `Finset.range (P.natDegree + 1)`. -/
theorem iSup_le_natDegree_eq_sup' {K : Type*} [CommRing K] (v : AbsoluteValue K ℝ)
    (P : Polynomial K) (x₀ : K) (R_v : ℝ) :
    (⨆ m ≤ P.natDegree, v (P.coeff m) * (max (v x₀) R_v) ^ m) =
      (Finset.range (P.natDegree + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ v (P.coeff m) * (max (v x₀) R_v) ^ m) := by
  let f : ℕ → ℝ := fun m ↦ v (P.coeff m) * (max (v x₀) R_v) ^ m
  let S : ℝ := (Finset.range (P.natDegree + 1)).sup' Finset.nonempty_range_add_one f
  have hf_nonneg : ∀ m, 0 ≤ f m := fun m ↦
    mul_nonneg (v.nonneg _) (pow_nonneg (le_max_of_le_left (v.nonneg x₀)) m)
  have hS0 : 0 ≤ S :=
    (hf_nonneg 0).trans (Finset.le_sup' f (Finset.mem_range.mpr (Nat.zero_lt_succ P.natDegree)))
  have hinner_eq : ∀ m, (⨆ (_ : m ≤ P.natDegree), f m) = if m ≤ P.natDegree then f m else 0 := by
    intro m
    split_ifs with hm
    · have _ : Unique (m ≤ P.natDegree) :=
        { default := hm
          uniq := fun _ ↦ Subsingleton.elim _ _ }
      exact ciSup_unique
    · have _ : IsEmpty (m ≤ P.natDegree) := ⟨hm⟩
      exact @Real.iSup_of_isEmpty (m ≤ P.natDegree) _ (fun _ ↦ f m)
  have hinner_le : ∀ m, (⨆ (_ : m ≤ P.natDegree), f m) ≤ S := by
    intro m
    rw [hinner_eq m]
    split_ifs with hm
    · exact Finset.le_sup' f (Finset.mem_range_succ_iff.mpr hm)
    · exact hS0
  have hbdd : BddAbove (Set.range fun m ↦ ⨆ (_ : m ≤ P.natDegree), f m) := by
    refine ⟨S, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hinner_le m
  refine le_antisymm (ciSup_le hinner_le) ?_
  refine Finset.sup'_le Finset.nonempty_range_add_one f fun m hm ↦ ?_
  have hm_le : m ≤ P.natDegree := Finset.mem_range_succ_iff.mp hm
  have hval : f m = ⨆ (_ : m ≤ P.natDegree), f m := by
    rw [hinner_eq m]
    simp [hm_le]
  rw [hval]
  exact le_ciSup hbdd m

/-- **Ultrametric non-archimedean Gauss/polydisk inequality for Hasse–Schmidt jets:** for any
non-archimedean `v : AbsoluteValue K ℝ` and `R_v > 0`,
`v (hasseSchmidtCoeff P x₀ i) * R_v ^ i ≤ ⨆ m ≤ P.natDegree, v (P.coeff m) * (max (v x₀) R_v) ^ m`.
-/
theorem nonarchimedean_hasseSchmidtCoeff_mul_pow_le {K : Type*} [CommRing K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (P : Polynomial K) (x₀ : K) (i : ℕ)
    {R_v : ℝ} (hR : 0 < R_v) :
    v (hasseSchmidtCoeff P x₀ i) * R_v ^ i ≤
      ⨆ m ≤ P.natDegree, v (P.coeff m) * (max (v x₀) R_v) ^ m := by
  rw [iSup_le_natDegree_eq_sup' v P x₀ R_v]
  exact nonarchimedean_hasseSchmidtCoeff_mul_pow_le_sup' hv P x₀ i hR

/-- **Non-archimedean unit-disk integrality:** if `v` is non-archimedean, `v (P.coeff m) ≤ 1` for
all `m`, and `v x₀ ≤ 1`, then `v (hasseSchmidtCoeff P x₀ i) ≤ 1` for all `i : ℕ`. -/
theorem nonarchimedean_hasseSchmidtCoeff_le_one {K : Type*} [CommRing K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {P : Polynomial K}
    (hP : ∀ m, v (P.coeff m) ≤ 1) {x₀ : K} (hx₀ : v x₀ ≤ 1) (i : ℕ) :
    v (hasseSchmidtCoeff P x₀ i) ≤ 1 := by
  have h1 := nonarchimedean_hasseSchmidtCoeff_mul_pow_le_sup' hv P x₀ i zero_lt_one
  rw [one_pow, mul_one] at h1
  refine h1.trans ?_
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun m _ ↦ ?_
  rw [max_eq_right hx₀, one_pow, mul_one]
  exact hP m

/-- For `P : Polynomial ℤ` and non-archimedean `v` with `v x₀ ≤ 1`,
`v (hasseSchmidtCoeff (P.map (algebraMap ℤ K)) x₀ i) ≤ 1`. -/
theorem nonarchimedean_hasseSchmidtCoeff_int_le_one {K : Type*} [CommRing K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (P : Polynomial ℤ)
    {x₀ : K} (hx₀ : v x₀ ≤ 1) (i : ℕ) :
    v (hasseSchmidtCoeff (P.map (algebraMap ℤ K)) x₀ i) ≤ 1 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [Subsingleton.elim (hasseSchmidtCoeff (P.map (algebraMap ℤ K)) x₀ i) 0, v.map_zero]
    exact zero_le_one
  · refine nonarchimedean_hasseSchmidtCoeff_le_one hv (fun m ↦ ?_) hx₀ i
    rw [Polynomial.coeff_map, algebraMap_int_eq, Int.coe_castRingHom]
    exact hv.apply_intCast_le_one (by simp) v.map_one v.map_neg

/-- Logarithmic form of non-archimedean unit-disk integrality (`Real.log ≤ 0`). -/
theorem nonarchimedean_log_hasseSchmidtCoeff_nonpos {K : Type*} [CommRing K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {P : Polynomial K}
    (hP : ∀ m, v (P.coeff m) ≤ 1) {x₀ : K} (hx₀ : v x₀ ≤ 1) (i : ℕ) :
    Real.log (v (hasseSchmidtCoeff P x₀ i)) ≤ 0 :=
  Real.log_nonpos (v.nonneg _) (nonarchimedean_hasseSchmidtCoeff_le_one hv hP hx₀ i)

/-- **Multivariate ultrametric Gauss/polydisk inequality for `mvHasseSchmidtCoeff`:** for
non-archimedean `v`, `hP : P.support.Nonempty`, and `R_v j > 0`, `v (mvHasseSchmidtCoeff P x₀ α)`
weighted by `∏ j, R_v j ^ α j` is bounded by the Gauss maximum over `s ∈ P.support`. -/
theorem nonarchimedean_mvHasseSchmidtCoeff_mul_prod_pow_le {ι K : Type*} [Fintype ι] [CommRing K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {P : MvPolynomial ι K}
    (hP : P.support.Nonempty) (x₀ : ι → K) (α : ι →₀ ℕ) {R_v : ι → ℝ} (hR : ∀ j, 0 < R_v j) :
    v (mvHasseSchmidtCoeff P x₀ α) * (∏ j, R_v j ^ α j) ≤
      P.support.sup' hP
        (fun s ↦ v (P.coeff s) * ∏ j, (max (v (x₀ j)) (R_v j)) ^ s j) := by
  obtain ⟨s₀, hs₀⟩ := hP
  have hs₀_nonneg : 0 ≤ v (P.coeff s₀) * ∏ j, (max (v (x₀ j)) (R_v j)) ^ s₀ j :=
    mul_nonneg (v.nonneg _)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_max_of_le_right (hR j).le) _)
  have hzero_le : 0 ≤ P.support.sup' ⟨s₀, hs₀⟩
      (fun s ↦ v (P.coeff s) * ∏ j, (max (v (x₀ j)) (R_v j)) ^ s j) :=
    hs₀_nonneg.trans
      (Finset.le_sup' (fun s ↦ v (P.coeff s) * ∏ j, (max (v (x₀ j)) (R_v j)) ^ s j) hs₀)
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [Subsingleton.elim (mvHasseSchmidtCoeff P x₀ α) 0, v.map_zero, zero_mul]
    exact hzero_le
  · rw [mvHasseSchmidtCoeff_eq_eval_hasseDeriv]
    rcases (MvPolynomial.hasseDeriv α P).support.eq_empty_or_nonempty with hsup | hsup
    · rw [MvPolynomial.support_eq_empty.mp hsup, map_zero, v.map_zero, zero_mul]
      exact hzero_le
    · rw [MvPolynomial.eval_eq']
      obtain ⟨m, hm, hle⟩ := hv.finset_image_add_of_nonempty
        (fun m ↦ (MvPolynomial.hasseDeriv α P).coeff m * ∏ j, x₀ j ^ m j) hsup
      have hmul : v (∑ k ∈ (MvPolynomial.hasseDeriv α P).support,
          (MvPolynomial.hasseDeriv α P).coeff k * ∏ j, x₀ j ^ k j) * (∏ j, R_v j ^ α j) ≤
            v ((MvPolynomial.hasseDeriv α P).coeff m * ∏ j, x₀ j ^ m j) * (∏ j, R_v j ^ α j) :=
        mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _)
      refine hmul.trans ?_
      have hm0 : (MvPolynomial.hasseDeriv α P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.hasseDeriv_coeff] at hm0
      have hs_mem : m + α ∈ P.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm0)
      have hcoeff : v ((MvPolynomial.hasseDeriv α P).coeff m) ≤ v (P.coeff (m + α)) :=
        MvPolynomial.abv_coeff_hasseDeriv_le_of_isNonarchimedean hv α m P
      rw [v.map_mul, map_prod, mul_assoc]
      have hprod : (∏ j, v (x₀ j ^ m j)) * (∏ j, R_v j ^ α j) ≤
          ∏ j, (max (v (x₀ j)) (R_v j)) ^ (m + α) j := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (v.nonneg _) (pow_nonneg (hR j).le _))
          fun j _ ↦ ?_
        rw [v.map_pow, Finsupp.add_apply, pow_add]
        exact mul_le_mul
          (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) (m j))
          (pow_le_pow_left₀ (hR j).le (le_max_right _ _) (α j))
          (pow_nonneg (hR j).le _)
          (pow_nonneg (le_max_of_le_left (v.nonneg _)) _)
      have hstep : v ((MvPolynomial.hasseDeriv α P).coeff m) *
          ((∏ j, v (x₀ j ^ m j)) * ∏ j, R_v j ^ α j) ≤
            v (P.coeff (m + α)) * ∏ j, (max (v (x₀ j)) (R_v j)) ^ (m + α) j :=
        mul_le_mul hcoeff hprod
          (mul_nonneg (Finset.prod_nonneg fun j _ ↦ v.nonneg _)
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _))
          (v.nonneg _)
      exact hstep.trans
        (Finset.le_sup' (fun s ↦ v (P.coeff s) * ∏ j, (max (v (x₀ j)) (R_v j)) ^ s j) hs_mem)

/-- Real binomial single-term dominance `(m.choose i : ℝ) * a ^ (m - i) * b ^ i ≤ (a + b) ^ m`. -/
private lemma choose_mul_pow_sub_mul_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m i : ℕ) :
    (Nat.choose m i : ℝ) * a ^ (m - i) * b ^ i ≤ (a + b) ^ m := by
  by_cases him : i ≤ m
  · rw [add_comm a b, add_pow b a m]
    have hmem : i ∈ Finset.range (m + 1) := Finset.mem_range_succ_iff.mpr him
    have hterm : (Nat.choose m i : ℝ) * a ^ (m - i) * b ^ i =
        b ^ i * a ^ (m - i) * (Nat.choose m i : ℝ) := by ring
    rw [hterm]
    exact Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hb k) (pow_nonneg ha (m - k)))
        (Nat.cast_nonneg _)) hmem
  · have hlt : m < i := Nat.lt_of_not_ge him
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
    exact pow_nonneg (add_nonneg ha hb) m

/-- **General Cauchy/triangle polydisk bound for `hasseSchmidtCoeff` under an arbitrary
`AbsoluteValue K ℝ`:** for `R > 0`,
`v (hasseSchmidtCoeff P x₀ i) * R ^ i ≤ ∑ m ∈ P.support, v (P.coeff m) * (v x₀ + R) ^ m`. -/
theorem abv_hasseSchmidtCoeff_mul_pow_le {K : Type*} [CommRing K] (v : AbsoluteValue K ℝ)
    (P : Polynomial K) (x₀ : K) (i : ℕ) {R : ℝ} (hR : 0 < R) :
    v (hasseSchmidtCoeff P x₀ i) * R ^ i ≤
      ∑ m ∈ P.support, v (P.coeff m) * (v x₀ + R) ^ m := by
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [Subsingleton.elim (hasseSchmidtCoeff P x₀ i) 0, v.map_zero, zero_mul]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (v.nonneg _) (pow_nonneg (add_nonneg (v.nonneg x₀) hR.le) m)
  · rw [hasseSchmidtCoeff_eq_sum_support]
    have hsum : v (∑ m ∈ P.support, P.coeff m * (Nat.choose m i : K) * x₀ ^ (m - i)) * R ^ i ≤
        (∑ m ∈ P.support, v (P.coeff m * (Nat.choose m i : K) * x₀ ^ (m - i))) * R ^ i :=
      mul_le_mul_of_nonneg_right (v.sum_le _ _) (pow_nonneg hR.le i)
    refine hsum.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [v.map_mul, v.map_mul, v.map_pow, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
    have hnat : v (Nat.choose m i : K) ≤ (Nat.choose m i : ℝ) := v.apply_nat_le_self _
    have h1 : v (Nat.choose m i : K) * (v x₀ ^ (m - i) * R ^ i) ≤
        (Nat.choose m i : ℝ) * v x₀ ^ (m - i) * R ^ i := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hnat
        (mul_nonneg (pow_nonneg (v.nonneg x₀) _) (pow_nonneg hR.le _))
    exact h1.trans (choose_mul_pow_sub_mul_pow_le (v.nonneg x₀) hR.le m i)

/-- **Archimedean Cauchy/triangle polydisk bound (`Polynomial ℝ`):** for `R > 0`,
`|hasseSchmidtCoeff P x₀ i| * R ^ i ≤ ∑ m ∈ P.support, |P.coeff m| * (|x₀| + R) ^ m`. -/
theorem abs_hasseSchmidtCoeff_mul_pow_le (P : Polynomial ℝ) (x₀ : ℝ) (i : ℕ)
    {R : ℝ} (hR : 0 < R) :
    |hasseSchmidtCoeff P x₀ i| * R ^ i ≤
      ∑ m ∈ P.support, |P.coeff m| * (|x₀| + R) ^ m :=
  abv_hasseSchmidtCoeff_mul_pow_le AbsoluteValue.abs P x₀ i hR

/-- Cauchy inverse-power decay bound for real Hasse–Schmidt Taylor jets (`R > 0`). -/
theorem abs_hasseSchmidtCoeff_le_div_pow (P : Polynomial ℝ) (x₀ : ℝ) (i : ℕ)
    {R : ℝ} (hR : 0 < R) :
    |hasseSchmidtCoeff P x₀ i| ≤
      (∑ m ∈ P.support, |P.coeff m| * (|x₀| + R) ^ m) / R ^ i := by
  rw [le_div_iff₀ (pow_pos hR i)]
  exact abs_hasseSchmidtCoeff_mul_pow_le P x₀ i hR

/-- Logarithmic archimedean Cauchy slope bound for nonzero real Hasse–Schmidt Taylor jets. -/
theorem log_abs_hasseSchmidtCoeff_le (P : Polynomial ℝ) (x₀ : ℝ) (i : ℕ)
    {R : ℝ} (hR : 0 < R) (hne : hasseSchmidtCoeff P x₀ i ≠ 0) :
    Real.log |hasseSchmidtCoeff P x₀ i| ≤
      Real.log (∑ m ∈ P.support, |P.coeff m| * (|x₀| + R) ^ m) - (i : ℝ) * Real.log R := by
  have habs : 0 < |hasseSchmidtCoeff P x₀ i| := abs_pos.mpr hne
  have hpow : 0 < R ^ i := pow_pos hR i
  have hbound := abs_hasseSchmidtCoeff_le_div_pow P x₀ i hR
  have hM : 0 < ∑ m ∈ P.support, |P.coeff m| * (|x₀| + R) ^ m := by
    have hdiv_pos : 0 < (∑ m ∈ P.support, |P.coeff m| * (|x₀| + R) ^ m) / R ^ i :=
      habs.trans_le hbound
    exact (div_pos_iff_of_pos_right hpow).mp hdiv_pos
  have hlog := Real.log_le_log habs hbound
  rwa [Real.log_div hM.ne' hpow.ne', Real.log_pow] at hlog

/-- **Multivariate Cauchy/triangle polydisk bound for `mvHasseSchmidtCoeff`:** for `R j > 0`,
`v (mvHasseSchmidtCoeff P x₀ α) * ∏ j, R j ^ α j` is bounded by
`∑ s ∈ P.support, v (P.coeff s) * ∏ j, (v (x₀ j) + R j) ^ s j`. -/
theorem abv_mvHasseSchmidtCoeff_mul_prod_pow_le {ι K : Type*} [Fintype ι] [CommRing K]
    (v : AbsoluteValue K ℝ) (P : MvPolynomial ι K) (x₀ : ι → K) (α : ι →₀ ℕ)
    {R : ι → ℝ} (hR : ∀ j, 0 < R j) :
    v (mvHasseSchmidtCoeff P x₀ α) * (∏ j, R j ^ α j) ≤
      ∑ s ∈ P.support, v (P.coeff s) * ∏ j, (v (x₀ j) + R j) ^ s j := by
  classical
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [Subsingleton.elim (mvHasseSchmidtCoeff P x₀ α) 0, v.map_zero, zero_mul]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (v.nonneg _)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (add_nonneg (v.nonneg _) (hR j).le) _)
  · rw [mvHasseSchmidtCoeff_eq_eval_hasseDeriv]
    have hp_sum : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
    conv_lhs => rw [hp_sum, map_sum, map_sum]
    have htri :
        v (∑ s ∈ P.support,
            MvPolynomial.eval x₀
              (MvPolynomial.hasseDeriv α (MvPolynomial.monomial s (P.coeff s)))) *
          (∏ j, R j ^ α j) ≤
        (∑ s ∈ P.support,
            v (MvPolynomial.eval x₀
              (MvPolynomial.hasseDeriv α (MvPolynomial.monomial s (P.coeff s))))) *
          (∏ j, R j ^ α j) :=
      mul_le_mul_of_nonneg_right (v.sum_le _ _)
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _)
    refine htri.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [MvPolynomial.hasseDeriv_monomial, MvPolynomial.eval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun j ↦ Nat.choose_zero_right (s j))]
    rw [Finsupp.prod_fintype _ _ (fun j ↦ pow_zero (x₀ j))]
    rw [v.map_mul, v.map_mul, map_prod, mul_comm (v ((∏ j, (s j).choose (α j) : ℕ) : K))]
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (v.nonneg (P.coeff s))
    have hnat : v ((∏ j, (s j).choose (α j) : ℕ) : K) ≤
        ∏ j, ((s j).choose (α j) : ℝ) := by
      refine (v.apply_nat_le_self _).trans_eq ?_
      push_cast
      rfl
    have h1 : v ((∏ j, (s j).choose (α j) : ℕ) : K) *
        ((∏ j, v (x₀ j ^ (s - α) j)) * ∏ j, R j ^ α j) ≤
          (∏ j, ((s j).choose (α j) : ℝ)) *
            ((∏ j, v (x₀ j ^ (s - α) j)) * ∏ j, R j ^ α j) :=
      mul_le_mul_of_nonneg_right hnat
        (mul_nonneg (Finset.prod_nonneg fun j _ ↦ v.nonneg _)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR j).le _))
    refine h1.trans ?_
    rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (v.nonneg _)) (pow_nonneg (hR j).le _))
      fun j _ ↦ ?_
    rw [v.map_pow, Finsupp.tsub_apply]
    exact choose_mul_pow_sub_mul_pow_le (v.nonneg (x₀ j)) (hR j).le (s j) (α j)

end LocalPolydiskJetBounds

/-! ### Section 5: `S`-Adelic Formal Leaf Radius (`AdelicJetRadius`) & Number-Field Jet Heights -/

section AdelicJetRadiusAndHeights

/-- **`S`-adelic formal leaf convergence-radius parameters** (`AdelicJetRadius`, Bost 2001,
§4.2.2): packages an archimedean Cauchy logarithmic radius `archLogRadius`, a finite set of primes
`badPrimes` where unnormalized iterated differential operators `D^i / i!` incur factorial
denominators, and a baseline logarithmic height offset `C₀`. -/
structure AdelicJetRadius where
  /-- Archimedean Cauchy logarithmic convergence radius `log R_∞`. -/
  archLogRadius : ℝ
  /-- Finite set of primes contributing `p`-adic factorial penalties `(log p) / (p - 1)`. -/
  badPrimes : Finset ℕ
  /-- Every element of `badPrimes` is a prime natural number. -/
  prime_badPrimes : ∀ p ∈ badPrimes, p.Prime
  /-- Baseline logarithmic height offset `C₀` independent of the jet order `i`. -/
  C₀ : ℝ

namespace AdelicJetRadius

/-- Linear `S`-adic factorial slope penalty `∑_{p ∈ badPrimes} (log p) / (p - 1)`. -/
noncomputable def badPrimeSlopePenalty (J : AdelicJetRadius) : ℝ :=
  ∑ p ∈ J.badPrimes, Real.log p / ((p : ℝ) - 1)

/-- Exact finite-order `S`-adic factorial penalty `∑_{p ∈ badPrimes} v_p(i!) * log p`. -/
noncomputable def exactBadPrimePenalty (J : AdelicJetRadius) (i : ℕ) : ℝ :=
  ∑ p ∈ J.badPrimes, padicFactorialPenalty p i

/-- Effective `S`-adelic logarithmic convergence radius `archLogRadius - badPrimeSlopePenalty`. -/
noncomputable def effectiveLogRadius (J : AdelicJetRadius) : ℝ :=
  J.archLogRadius - J.badPrimeSlopePenalty

/-- Exact order-`i` `S`-adelic jet evaluation height upper bound. -/
noncomputable def exactJetHeightBound (J : AdelicJetRadius) (i : ℕ) : ℝ :=
  J.C₀ - (i : ℝ) * J.archLogRadius + J.exactBadPrimePenalty i

/-- Linearized order-`i` `S`-adelic jet height upper bound `C₀ + i * (-effectiveLogRadius)`. -/
noncomputable def linearJetHeightBound (J : AdelicJetRadius) (i : ℕ) : ℝ :=
  J.C₀ + (i : ℝ) * (-J.effectiveLogRadius)

/-- Pure Hasse–Schmidt divided-power `AdelicJetRadius` with `badPrimes = ∅`. -/
def dividedPower (archLogRadius C₀ : ℝ) : AdelicJetRadius :=
  ⟨archLogRadius, ∅, by simp, C₀⟩

@[simp] theorem exactBadPrimePenalty_zero (J : AdelicJetRadius) :
    J.exactBadPrimePenalty 0 = 0 := by simp [exactBadPrimePenalty]

@[simp] theorem exactBadPrimePenalty_one (J : AdelicJetRadius) :
    J.exactBadPrimePenalty 1 = 0 := by simp [exactBadPrimePenalty]

@[simp] theorem exactJetHeightBound_zero (J : AdelicJetRadius) :
    J.exactJetHeightBound 0 = J.C₀ := by simp [exactJetHeightBound]

@[simp] theorem linearJetHeightBound_zero (J : AdelicJetRadius) :
    J.linearJetHeightBound 0 = J.C₀ := by simp [linearJetHeightBound]

@[simp] theorem dividedPower_badPrimeSlopePenalty (r C₀ : ℝ) :
    (dividedPower r C₀).badPrimeSlopePenalty = 0 := by simp [dividedPower, badPrimeSlopePenalty]

@[simp] theorem dividedPower_effectiveLogRadius (r C₀ : ℝ) :
    (dividedPower r C₀).effectiveLogRadius = r := by
  simp [dividedPower, effectiveLogRadius, badPrimeSlopePenalty]

/-- `badPrimeSlopePenalty` equals `∑ p ∈ J.badPrimes, padicSlopePenaltyCoeff p`. -/
theorem badPrimeSlopePenalty_eq_sum_coeff (J : AdelicJetRadius) :
    J.badPrimeSlopePenalty = ∑ p ∈ J.badPrimes, padicSlopePenaltyCoeff p := rfl

/-- `badPrimeSlopePenalty` is nonnegative because every `p ∈ J.badPrimes` is prime. -/
theorem badPrimeSlopePenalty_nonneg (J : AdelicJetRadius) : 0 ≤ J.badPrimeSlopePenalty := by
  rw [badPrimeSlopePenalty_eq_sum_coeff]
  exact Finset.sum_nonneg fun p hp ↦ (padicSlopePenaltyCoeff_pos (J.prime_badPrimes p hp)).le

/-- Whenever `J.badPrimes` is nonempty, `J.badPrimeSlopePenalty > 0`. -/
theorem badPrimeSlopePenalty_pos_of_nonempty (J : AdelicJetRadius) (hne : J.badPrimes.Nonempty) :
    0 < J.badPrimeSlopePenalty := by
  rw [badPrimeSlopePenalty_eq_sum_coeff]
  exact Finset.sum_pos (fun p hp ↦ padicSlopePenaltyCoeff_pos (J.prime_badPrimes p hp)) hne

/-- **Multi-prime Bost Lemma 4.11 bound:**
`exactBadPrimePenalty J i ≤ i * badPrimeSlopePenalty J`. -/
theorem exactBadPrimePenalty_le_mul_badPrimeSlopePenalty (J : AdelicJetRadius) (i : ℕ) :
    J.exactBadPrimePenalty i ≤ (i : ℝ) * J.badPrimeSlopePenalty := by
  rw [exactBadPrimePenalty, badPrimeSlopePenalty_eq_sum_coeff, Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦ padicFactorialPenalty_le (J.prime_badPrimes p hp) i

/-- **Strict multi-prime Bost Lemma 4.11 bound** when `1 ≤ i` and `J.badPrimes.Nonempty`. -/
theorem exactBadPrimePenalty_lt_mul_badPrimeSlopePenalty (J : AdelicJetRadius) {i : ℕ}
    (hi : 1 ≤ i) (hne : J.badPrimes.Nonempty) :
    J.exactBadPrimePenalty i < (i : ℝ) * J.badPrimeSlopePenalty := by
  rw [exactBadPrimePenalty, badPrimeSlopePenalty_eq_sum_coeff, Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty hne fun p hp ↦
    padicFactorialPenalty_lt (J.prime_badPrimes p hp) hi

/-- **Exact-to-linear `S`-adelic jet height bound:**
`J.exactJetHeightBound i ≤ J.C₀ + i * (-J.effectiveLogRadius)`. -/
theorem exactJetHeightBound_le_linearJetHeightBound (J : AdelicJetRadius) (i : ℕ) :
    J.exactJetHeightBound i ≤ J.C₀ + (i : ℝ) * (-J.effectiveLogRadius) := by
  have hbad := J.exactBadPrimePenalty_le_mul_badPrimeSlopePenalty i
  rw [exactJetHeightBound, effectiveLogRadius]
  linarith

/-- **Linear-in-`i` `S`-adelic jet morphism height bound (Bost 2001, §4.2.2):** any sequence
`jetMorphismHeight : ℕ → ℝ` bounded order-by-order by `J.exactJetHeightBound i` satisfies
`jetMorphismHeight i ≤ J.C₀ + i * (-J.effectiveLogRadius)` for all `i : ℕ`. -/
theorem jetMorphismHeight_le_linear (J : AdelicJetRadius) {jetMorphismHeight : ℕ → ℝ}
    (hjet : ∀ i, jetMorphismHeight i ≤ J.exactJetHeightBound i) (i : ℕ) :
    jetMorphismHeight i ≤ J.C₀ + (i : ℝ) * (-J.effectiveLogRadius) :=
  (hjet i).trans (J.exactJetHeightBound_le_linearJetHeightBound i)

/-- **Graded subquotient jet height summation bound** across jet orders `0 ≤ i < k`. -/
theorem sum_graded_jetMorphismHeight_le (J : AdelicJetRadius) {jetMorphismHeight : ℕ → ℝ}
    (hjet : ∀ i, jetMorphismHeight i ≤ J.exactJetHeightBound i) (r : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (r i : ℝ) * jetMorphismHeight i ≤
      J.C₀ * (∑ i ∈ Finset.range k, (r i : ℝ)) +
        (-J.effectiveLogRadius) * (∑ i ∈ Finset.range k, (r i : ℝ) * (i : ℝ)) := by
  have hstep : ∑ i ∈ Finset.range k, (r i : ℝ) * jetMorphismHeight i ≤
      ∑ i ∈ Finset.range k, (r i : ℝ) * (J.C₀ + (i : ℝ) * (-J.effectiveLogRadius)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (J.jetMorphismHeight_le_linear hjet i) (Nat.cast_nonneg _)
  refine hstep.trans_eq ?_
  have hcalc : ∀ i : ℕ, (r i : ℝ) * (J.C₀ + (i : ℝ) * (-J.effectiveLogRadius)) =
      J.C₀ * (r i : ℝ) + (-J.effectiveLogRadius) * ((r i : ℝ) * (i : ℝ)) := fun _ ↦ by ring
  simp only [hcalc, Finset.sum_add_distrib, ← Finset.mul_sum]

end AdelicJetRadius

/-- **Coefficient `ℓ¹`-length bound for multivariate integer Hasse derivatives:** if
`P : MvPolynomial ι ℤ` has partial degrees `P.degreeOf j ≤ L j`, then the `ℓ¹`-length of
`MvPolynomial.hasseDeriv α P` is at most `2 ^ (∑ j, L j)` times that of `P`. -/
theorem sum_abs_coeff_hasseDeriv_le {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℤ)
    {L : ι → ℕ} (hL : ∀ j, P.degreeOf j ≤ L j) (α : ι →₀ ℕ) :
    ∑ m ∈ (MvPolynomial.hasseDeriv α P).support, |((MvPolynomial.hasseDeriv α P).coeff m : ℝ)| ≤
      (2 : ℝ) ^ (∑ j, L j) * ∑ s ∈ P.support, |(P.coeff s : ℝ)| := by
  classical
  let emb : (ι →₀ ℕ) ↪ (ι →₀ ℕ) :=
    ⟨fun m ↦ m + α, fun m₁ m₂ h ↦ add_right_cancel h⟩
  have hsub : (MvPolynomial.hasseDeriv α P).support.map emb ⊆ P.support := by
    intro s hs
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hs
    have hm0 : (MvPolynomial.hasseDeriv α P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.hasseDeriv_coeff] at hm0
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm0)
  have hterm : ∀ m ∈ (MvPolynomial.hasseDeriv α P).support,
      |((MvPolynomial.hasseDeriv α P).coeff m : ℝ)| ≤
        (2 : ℝ) ^ (∑ j, L j) * |(P.coeff (m + α) : ℝ)| := by
    intro m hm
    have hm0 : (MvPolynomial.hasseDeriv α P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.hasseDeriv_coeff] at hm0 ⊢
    have hs_mem : m + α ∈ P.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm0)
    let c : ℕ := α.prod fun j k ↦ (m j + k).choose k
    change |(((c : ℤ) * P.coeff (m + α) : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ (∑ j, L j) * |(P.coeff (m + α) : ℝ)|
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hprod_eq : c = α.prod fun j k ↦ ((m + α) j).choose k :=
      Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
    have hchoose : c ≤ 2 ^ (m + α).degree :=
      hprod_eq ▸ Finsupp.prod_choose_le_two_pow_degree α (m + α)
    have hdeg_le : (m + α).degree ≤ ∑ j, L j := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun j _ ↦ (MvPolynomial.monomial_le_degreeOf j hs_mem).trans (hL j)
    exact_mod_cast hchoose.trans (Nat.pow_le_pow_right (by norm_num) hdeg_le)
  calc
    ∑ m ∈ (MvPolynomial.hasseDeriv α P).support, |((MvPolynomial.hasseDeriv α P).coeff m : ℝ)|
        ≤ ∑ m ∈ (MvPolynomial.hasseDeriv α P).support,
            (2 : ℝ) ^ (∑ j, L j) * |(P.coeff (m + α) : ℝ)| := Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ (∑ j, L j) *
          ∑ m ∈ (MvPolynomial.hasseDeriv α P).support, |(P.coeff (emb m) : ℝ)| := by
          rw [← Finset.mul_sum]
          rfl
    _ = (2 : ℝ) ^ (∑ j, L j) *
          ∑ s ∈ (MvPolynomial.hasseDeriv α P).support.map emb, |(P.coeff s : ℝ)| := by
          rw [Finset.sum_map]
    _ ≤ (2 : ℝ) ^ (∑ j, L j) * ∑ s ∈ P.support, |(P.coeff s : ℝ)| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _)
            (pow_nonneg zero_le_two _)

private lemma mvHasseSchmidtCoeff_map_int_eq_aeval {ι K : Type*} [CommRing K]
    (P : MvPolynomial ι ℤ) (x₀ : ι → K) (α : ι →₀ ℕ) :
    mvHasseSchmidtCoeff (MvPolynomial.map (algebraMap ℤ K) P) x₀ α =
      MvPolynomial.aeval x₀ (MvPolynomial.hasseDeriv α P) := by
  rw [mvHasseSchmidtCoeff_eq_eval_hasseDeriv, MvPolynomial.hasseDeriv_map]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]

/-- **Number-field logarithmic height bound for multivariate Hasse–Schmidt jets (exact `∂^α P`
form):** couples `mvHasseSchmidtCoeff` directly with `Height.logHeight₁_aeval_le`. -/
theorem logHeight₁_mvHasseSchmidtCoeff_le_raw {ι K : Type*} [Fintype ι] [Field K]
    [NumberField K] {P : MvPolynomial ι ℤ} {L : ι → ℕ} (hL : ∀ j, P.degreeOf j ≤ L j)
    (x₀ : ι → K) (α : ι →₀ ℕ) :
    Height.logHeight₁ (mvHasseSchmidtCoeff (MvPolynomial.map (algebraMap ℤ K) P) x₀ α) ≤
      (Module.finrank ℚ K : ℝ) *
          Real.log (∑ m ∈ (MvPolynomial.hasseDeriv α P).support,
            |((MvPolynomial.hasseDeriv α P).coeff m : ℝ)|) +
        ∑ j, ((L j - α j : ℕ) : ℝ) * Height.logHeight₁ (x₀ j) := by
  rw [mvHasseSchmidtCoeff_map_int_eq_aeval]
  have hdeg : ∀ j, (MvPolynomial.hasseDeriv α P).degreeOf j ≤ L j - α j := fun j ↦
    (MvPolynomial.degreeOf_hasseDeriv_le α P j).trans (Nat.sub_le_sub_right (hL j) (α j))
  have hbound := Height.logHeight₁_aeval_le hdeg x₀
  rwa [NumberField.totalWeight_eq_finrank] at hbound

/-- **Number-field logarithmic height bound for multivariate Hasse–Schmidt jets:** for nonzero
`P : MvPolynomial ι ℤ` with `P.degreeOf j ≤ L j`, `x₀ : ι → K`, and `α : ι →₀ ℕ`, bounds
`Height.logHeight₁` in terms of `ℓ(P)` and `L j - α j` with zero `α!` denominator penalty. -/
theorem logHeight₁_mvHasseSchmidtCoeff_le {ι K : Type*} [Fintype ι] [Field K]
    [NumberField K] {P : MvPolynomial ι ℤ} (hP : P ≠ 0) {L : ι → ℕ}
    (hL : ∀ j, P.degreeOf j ≤ L j) (x₀ : ι → K) (α : ι →₀ ℕ) :
    Height.logHeight₁ (mvHasseSchmidtCoeff (MvPolynomial.map (algebraMap ℤ K) P) x₀ α) ≤
      (Module.finrank ℚ K : ℝ) *
          ((∑ j, (L j : ℝ)) * Real.log 2 + Real.log (∑ s ∈ P.support, |(P.coeff s : ℝ)|)) +
        ∑ j, ((L j - α j : ℕ) : ℝ) * Height.logHeight₁ (x₀ j) := by
  have hlenP : 1 ≤ ∑ s ∈ P.support, |(P.coeff s : ℝ)| := MvPolynomial.one_le_sum_abs_coeff hP
  have hlogP_nonneg : 0 ≤ Real.log (∑ s ∈ P.support, |(P.coeff s : ℝ)|) :=
    Real.log_nonneg hlenP
  rcases eq_or_ne (MvPolynomial.hasseDeriv α P) 0 with hQ0 | hQ
  · rw [mvHasseSchmidtCoeff_map_int_eq_aeval, hQ0, map_zero, Height.logHeight₁_zero]
    have hterm1 : 0 ≤ (Module.finrank ℚ K : ℝ) *
        ((∑ j, (L j : ℝ)) * Real.log 2 + Real.log (∑ s ∈ P.support, |(P.coeff s : ℝ)|)) := by
      refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ hlogP_nonneg)
      exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
    have hterm2 : 0 ≤ ∑ j, ((L j - α j : ℕ) : ℝ) * Height.logHeight₁ (x₀ j) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Height.zero_le_logHeight₁ (x₀ j))
    exact add_nonneg hterm1 hterm2
  · refine (logHeight₁_mvHasseSchmidtCoeff_le_raw hL x₀ α).trans ?_
    refine add_le_add ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hQ_pos : 0 < ∑ m ∈ (MvPolynomial.hasseDeriv α P).support,
        |((MvPolynomial.hasseDeriv α P).coeff m : ℝ)| :=
      zero_lt_one.trans_le (MvPolynomial.one_le_sum_abs_coeff hQ)
    have hP_pos : 0 < ∑ s ∈ P.support, |(P.coeff s : ℝ)| := zero_lt_one.trans_le hlenP
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (∑ j, L j) := pow_pos zero_lt_two _
    have hlog := Real.log_le_log hQ_pos (sum_abs_coeff_hasseDeriv_le P hL α)
    rw [Real.log_mul h2_pos.ne' hP_pos.ne', Real.log_pow, Nat.cast_sum] at hlog
    exact hlog

private lemma coeff_toMvPolynomial_fin_one {R : Type*} [CommRing R] (P : Polynomial R)
    (s : Fin 1 →₀ ℕ) : (P.toMvPolynomial (0 : Fin 1)).coeff s = P.coeff (s 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.toMvPolynomial_monomial, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    have hiff : Finsupp.single (0 : Fin 1) n = s ↔ n = s 0 :=
      ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0, fun h ↦ Finsupp.ext fun j ↦ by
        rw [Subsingleton.elim j 0, Finsupp.single_eq_same, h]⟩
    simp [hiff]

private lemma map_toMvPolynomial {R S σ : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Polynomial R) (j : σ) :
    MvPolynomial.map f (P.toMvPolynomial j) = (P.map f).toMvPolynomial j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.toMvPolynomial_monomial]
    rw [Polynomial.toMvPolynomial_monomial, MvPolynomial.map_monomial]

private lemma sum_abs_coeff_toMvPolynomial_fin_one (P : Polynomial ℤ) :
    ∑ s ∈ (P.toMvPolynomial (0 : Fin 1)).support,
      |((P.toMvPolynomial (0 : Fin 1)).coeff s : ℝ)| = ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
  let emb : ℕ ↪ (Fin 1 →₀ ℕ) :=
    ⟨fun m ↦ Finsupp.single 0 m, fun _ _ h ↦ by simpa using DFunLike.congr_fun h 0⟩
  have hemb_apply : ∀ m : ℕ, (emb m) 0 = m := fun _ ↦ Finsupp.single_eq_same
  have hsup : (P.toMvPolynomial (0 : Fin 1)).support = P.support.map emb := by
    ext s
    simp only [MvPolynomial.mem_support_iff, coeff_toMvPolynomial_fin_one, Finset.mem_map,
      Polynomial.mem_support_iff]
    refine ⟨fun hs ↦ ⟨s 0, hs, Finsupp.ext fun j ↦ ?_⟩, fun ⟨m, hm, hm_eq⟩ ↦ ?_⟩
    · rw [Subsingleton.elim j 0]
      exact hemb_apply (s 0)
    · rwa [← hm_eq, hemb_apply]
  rw [hsup, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_toMvPolynomial_fin_one, hemb_apply]

/-- **Number-field logarithmic height bound for univariate Hasse–Schmidt jets:** for nonzero
`P : Polynomial ℤ`, `x₀ : K`, and `i : ℕ`,
`h(hasseSchmidtCoeff P_K x₀ i) ≤ [K : ℚ] * (deg P * log 2 + log ℓ(P)) + (deg P - i) * h(x₀)`. -/
theorem logHeight₁_hasseSchmidtCoeff_le {K : Type*} [Field K] [NumberField K]
    {P : Polynomial ℤ} (hP : P ≠ 0) (x₀ : K) (i : ℕ) :
    Height.logHeight₁ (hasseSchmidtCoeff (P.map (algebraMap ℤ K)) x₀ i) ≤
      (Module.finrank ℚ K : ℝ) *
          ((P.natDegree : ℝ) * Real.log 2 + Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|)) +
        ((P.natDegree - i : ℕ) : ℝ) * Height.logHeight₁ x₀ := by
  let Q : MvPolynomial (Fin 1) ℤ := P.toMvPolynomial 0
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP
    exact Polynomial.toMvPolynomial_injective (0 : Fin 1) (by simpa [Q] using h0)
  have hdegQ : ∀ j : Fin 1, Q.degreeOf j ≤ P.natDegree := by
    intro j
    rw [Subsingleton.elim j 0, MvPolynomial.degreeOf_le_iff]
    intro s hs
    rw [MvPolynomial.mem_support_iff, coeff_toMvPolynomial_fin_one] at hs
    exact Polynomial.le_natDegree_of_ne_zero hs
  have heq_jet : hasseSchmidtCoeff (P.map (algebraMap ℤ K)) x₀ i =
      mvHasseSchmidtCoeff (MvPolynomial.map (algebraMap ℤ K) Q) (fun _ ↦ x₀)
        (Finsupp.single 0 i) := by
    rw [map_toMvPolynomial (algebraMap ℤ K) P 0, mvHasseSchmidtCoeff_single_toMvPolynomial]
  rw [heq_jet]
  have hmv := logHeight₁_mvHasseSchmidtCoeff_le hQ_ne hdegQ (fun _ ↦ x₀) (Finsupp.single 0 i)
  simpa [Q, sum_abs_coeff_toMvPolynomial_fin_one] using hmv

/-- **Liouville finite-place valuation order bound for multivariate Hasse–Schmidt jets** at a
height-one prime ideal `v` of `𝓞 K`. -/
theorem neg_log_valuation_mvHasseSchmidtCoeff_mul_log_absNorm_le {ι K : Type*} [Fintype ι]
    [Field K] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {P : MvPolynomial ι ℤ} (hP : P ≠ 0) {L : ι → ℕ} (hL : ∀ j, P.degreeOf j ≤ L j)
    (x₀ : ι → K) (α : ι →₀ ℕ) :
    -WithZero.log (v.valuation K
        (mvHasseSchmidtCoeff (MvPolynomial.map (algebraMap ℤ K) P) x₀ α)) *
      Real.log (Ideal.absNorm v.asIdeal) ≤
      (Module.finrank ℚ K : ℝ) *
          ((∑ j, (L j : ℝ)) * Real.log 2 + Real.log (∑ s ∈ P.support, |(P.coeff s : ℝ)|)) +
        ∑ j, ((L j - α j : ℕ) : ℝ) * Height.logHeight₁ (x₀ j) := by
  have hneg : -((WithZero.log (v.valuation K
      (mvHasseSchmidtCoeff (MvPolynomial.map (algebraMap ℤ K) P) x₀ α)) : ℤ) : ℝ) ≤
        |WithZero.log (v.valuation K
          (mvHasseSchmidtCoeff (MvPolynomial.map (algebraMap ℤ K) P) x₀ α))| := by
    exact_mod_cast neg_le_abs _
  refine (mul_le_mul_of_nonneg_right hneg (Real.log_natCast_nonneg _)).trans ?_
  exact (v.abs_log_valuation_mul_log_absNorm_le_logHeight₁ _).trans
    (logHeight₁_mvHasseSchmidtCoeff_le hP hL x₀ α)

/-- Canonical pure divided-power `AdelicJetRadius` associated to `P : Polynomial ℤ` and `x₀ : K`
over a number field `K` (`badPrimes = ∅`, `archLogRadius = h(x₀)`). -/
noncomputable def polynomialJetRadius (K : Type*) [Field K] [NumberField K]
    (P : Polynomial ℤ) (x₀ : K) : AdelicJetRadius :=
  AdelicJetRadius.dividedPower (Height.logHeight₁ x₀)
    ((Module.finrank ℚ K : ℝ) *
        ((P.natDegree : ℝ) * Real.log 2 + Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|)) +
      (P.natDegree : ℝ) * Height.logHeight₁ x₀)

/-- Coupling `polynomialJetRadius` with `logHeight₁_hasseSchmidtCoeff_le`: for nonzero
`P : Polynomial ℤ` and `i ≤ P.natDegree`, the logarithmic height of the `i`-th Hasse–Schmidt jet
is bounded by `C₀ + i * (-effectiveLogRadius)`. -/
theorem logHeight₁_hasseSchmidtCoeff_le_polynomialJetRadius {K : Type*} [Field K]
    [NumberField K] {P : Polynomial ℤ} (hP : P ≠ 0) (x₀ : K) {i : ℕ}
    (hi : i ≤ P.natDegree) :
    Height.logHeight₁ (hasseSchmidtCoeff (P.map (algebraMap ℤ K)) x₀ i) ≤
      (polynomialJetRadius K P x₀).C₀ +
        (i : ℝ) * (-(polynomialJetRadius K P x₀).effectiveLogRadius) := by
  refine (logHeight₁_hasseSchmidtCoeff_le hP x₀ i).trans_eq ?_
  have heff : (polynomialJetRadius K P x₀).effectiveLogRadius = Height.logHeight₁ x₀ :=
    AdelicJetRadius.dividedPower_effectiveLogRadius _ _
  have hc0 : (polynomialJetRadius K P x₀).C₀ =
      (Module.finrank ℚ K : ℝ) *
          ((P.natDegree : ℝ) * Real.log 2 + Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|)) +
        (P.natDegree : ℝ) * Height.logHeight₁ x₀ := rfl
  rw [heff, hc0, Nat.cast_sub hi]
  ring

/-- Closed unramified ground `AdelicJetRadius` with `archLogRadius = 1`, `badPrimes = ∅`, and
`C₀ = 0`. -/
def unitDividedPowerJetRadius : AdelicJetRadius :=
  AdelicJetRadius.dividedPower 1 0

/-- Closed `2`-adically ramified ground `AdelicJetRadius` with `archLogRadius = 2`,
`badPrimes = {2}`, and `C₀ = 1`. -/
def dyadicRamifiedJetRadius : AdelicJetRadius where
  archLogRadius := 2
  badPrimes := {2}
  prime_badPrimes p hp := by
    rw [Finset.mem_singleton.mp hp]
    exact Nat.prime_two
  C₀ := 1

/-- Exact evaluations of the closed ground `AdelicJetRadius` producers
`unitDividedPowerJetRadius` and `dyadicRamifiedJetRadius`. -/
theorem ground_adelicJetRadius_properties :
    unitDividedPowerJetRadius.badPrimeSlopePenalty = 0 ∧
      unitDividedPowerJetRadius.effectiveLogRadius = 1 ∧
      0 < dyadicRamifiedJetRadius.badPrimeSlopePenalty ∧
      dyadicRamifiedJetRadius.effectiveLogRadius = 2 - Real.log 2 := by
  refine ⟨AdelicJetRadius.dividedPower_badPrimeSlopePenalty 1 0,
    AdelicJetRadius.dividedPower_effectiveLogRadius 1 0,
    dyadicRamifiedJetRadius.badPrimeSlopePenalty_pos_of_nonempty (Finset.singleton_nonempty 2), ?_⟩
  simp only [dyadicRamifiedJetRadius, AdelicJetRadius.effectiveLogRadius,
    AdelicJetRadius.badPrimeSlopePenalty, Finset.sum_singleton, Nat.cast_ofNat]
  norm_num

end AdelicJetRadiusAndHeights

end Arakelov.JetFiltrationSlope
