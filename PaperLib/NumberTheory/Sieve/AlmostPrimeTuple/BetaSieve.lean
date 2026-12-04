/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Sieve.AlmostPrimeTuple.Defs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.BetaSieveLemma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Chebyshev

/-!
# Unconditional Rosser–Iwaniec Beta-Sieve Almost-Prime Tuple Bounds

This module proves an unconditional Rosser–Iwaniec lower-bound beta-sieve theorem for simultaneous
almost-prime values of admissible $k$-tuples of integer linear forms $L_i(n) = a_i n + b_i$
($1 \le k$, $a_i > 0$, no fixed prime divisor):
* **Explicit beta-sieve multiplicity exponent** (`PaperLib.Nat.betaSieveAlmostPrimeBound`):
  $r_k = 20 k + 40$, together with positivity, monotonicity, and the comparison
  `Nat.heathBrownAlmostPrimeBound k ≤ PaperLib.Nat.betaSieveAlmostPrimeBound k`;
* **Chinese Remainder Theorem pre-sieving and Mertens normalization**: shifting $n = W m + n_0$
  along $W = \prod_{p < w_0} p$ removes all small prime factors $p < w_0$, establishes the
  one-sided sieve dimension condition `Nat.IsOneSidedSieveDimension` of dimension $k$ and
  parameter $2$ for the pre-sieved density $\widetilde{g}$ with $\widetilde{\rho}(d) \le d^{1/4}$
  for $d \mid P$, and bounds the Euler product
  $\prod_{p \mid P} (1 - \widetilde{g}(p)) \ge c_0 / (\log z)^k$;
* **Roughness prime-factor multiplicity bound** (`PaperLib.Nat.cardFactors_le_of_prime_dvd_ge`):
  if every prime divisor of $N \ge 1$ is at least $z > 1$ and $N < z^{r + 1}$, then
  $\Omega(N) \le r$;
* **Main unconditional beta-sieve almost-prime $k$-tuple theorem**
  (`PaperLib.Int.exists_almostPrimeTupleCount_betaSieve_ge`), bundled admissibility and threshold
  forms, upward multiplicity monotonicity, unbounded witness extraction, and infinitude;
* **Sharpness counterexamples and $k = 1$ prime base case**: vanishing for $L_i(x) = 2^{r+1} x$
  (fixed prime divisor) and $L_i(x) = -x$ (negative leading coefficient), and Chebyshev's
  $\asymp x / \log x$ lower bound at $k = 1$, $r = 1$ for $L_1(x) = x$.

## Main definitions

- `PaperLib.Nat.betaSieveAlmostPrimeBound`, `PaperLib.Nat.betaSieveAlmostPrimeBound_def`

## Main results

- `PaperLib.Nat.one_le_betaSieveAlmostPrimeBound`, `PaperLib.Nat.betaSieveAlmostPrimeBound_pos`,
  `PaperLib.Nat.betaSieveAlmostPrimeBound_mono`,
  `PaperLib.Nat.heathBrownAlmostPrimeBound_le_betaSieveAlmostPrimeBound`,
  `PaperLib.Nat.cardFactors_le_of_prime_dvd_ge`
- `PaperLib.Int.exists_almostPrimeTupleCount_betaSieve_ge`,
  `PaperLib.Int.IsAdmissibleLinearTuple.exists_almostPrimeTupleCount_betaSieve_ge`,
  `PaperLib.Int.IsAdmissibleLinearTuple.exists_threshold_almostPrimeTupleCount_betaSieve_ge`,
  `PaperLib.Int.exists_almostPrimeTupleCount_ge_of_betaSieve_le`,
  `PaperLib.Int.exists_gt_almostPrimeTuple_betaSieve`,
  `PaperLib.Int.infinite_almostPrimeTuple_betaSieve`,
  `PaperLib.Int.IsAdmissibleLinearTuple.infinite_almostPrimeTuple_betaSieve`
- `PaperLib.Int.almostPrimeTupleCount_two_pow_mul_eq_zero`,
  `PaperLib.Int.almostPrimeTupleCount_neg_one_mul_eq_zero`,
  `PaperLib.Int.exists_almostPrimeTupleCount_one_zero_prime_ge`

## References

* H. Iwaniec, *Rosser's sieve*, Acta Arithmetica 36 (1980), 171–202,
  `doi:10.4064/aa-36-2-171-202`.
* J. Friedlander and H. Iwaniec, *Opera de Cribro*, American Mathematical Society Colloquium
  Publications 57 (2010), `doi:10.1090/coll/057`.
* G. Greaves, *Sieves in Number Theory*, Springer (2001), `doi:10.1007/978-3-662-04658-6`.
* D. A. Goldston, S. W. Graham, J. Pintz, and C. Y. Yıldırım, *Small gaps between primes or
  almost primes*, Transactions of the American Mathematical Society 361 (2009),
  `doi:10.1090/s0002-9947-09-04788-6`.

## Tags

sieve theory, beta-sieve, almost-prime tuples, Rosser-Iwaniec sieve, admissible linear forms
-/

public section

namespace PaperLib.Nat

/-- Explicit Rosser–Iwaniec beta-sieve almost-prime multiplicity exponent $r_k = 20 k + 40$ for
$k$-tuples of admissible integer linear forms. This is an explicit linear bound arising from the
beta-sieve Fundamental Lemma parameters rather than a sharp textbook constant. -/
@[expose]
def betaSieveAlmostPrimeBound (k : ℕ) : ℕ :=
  20 * k + 40

/-- Definitional unfolding of `PaperLib.Nat.betaSieveAlmostPrimeBound`. -/
lemma betaSieveAlmostPrimeBound_def (k : ℕ) : betaSieveAlmostPrimeBound k = 20 * k + 40 :=
  rfl

/-- For every $k \in \mathbb{N}$, $1 \le 20 k + 40$. -/
theorem one_le_betaSieveAlmostPrimeBound (k : ℕ) : 1 ≤ betaSieveAlmostPrimeBound k := by
  rw [betaSieveAlmostPrimeBound_def]; omega

/-- For every $k \in \mathbb{N}$, $0 < 20 k + 40$. -/
theorem betaSieveAlmostPrimeBound_pos (k : ℕ) : 0 < betaSieveAlmostPrimeBound k :=
  one_le_betaSieveAlmostPrimeBound k

/-- `PaperLib.Nat.betaSieveAlmostPrimeBound` is monotone nondecreasing on $\mathbb{N}$. -/
theorem betaSieveAlmostPrimeBound_mono : Monotone betaSieveAlmostPrimeBound := by
  intro k₁ k₂ hk; rw [betaSieveAlmostPrimeBound_def, betaSieveAlmostPrimeBound_def]; omega

private lemma three_mul_sq_add_lt_two_pow (k : ℕ) : 3 * k ^ 2 + 4 * k + 4 < 2 ^ (k + 3) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · decide
    · decide
    · decide
    · have hm := ih (m + 2) (by omega)
      have hquad : 3 * (m + 3) ^ 2 + 4 * (m + 3) + 4 <
          2 * (3 * (m + 2) ^ 2 + 4 * (m + 2) + 4) := by nlinarith
      calc 3 * (m + 3) ^ 2 + 4 * (m + 3) + 4
          < 2 * (3 * (m + 2) ^ 2 + 4 * (m + 2) + 4) := hquad
        _ < 2 * 2 ^ (m + 2 + 3) := by omega
        _ = 2 ^ (m + 3 + 3) := by rw [← pow_succ']

/-- Heath-Brown's logarithmic almost-prime exponent $G_k$ is at most
`PaperLib.Nat.betaSieveAlmostPrimeBound k` for every $k \in \mathbb{N}$. -/
theorem heathBrownAlmostPrimeBound_le_betaSieveAlmostPrimeBound (k : ℕ) :
    Nat.heathBrownAlmostPrimeBound k ≤ betaSieveAlmostPrimeBound k := by
  rw [Nat.heathBrownAlmostPrimeBound_def, betaSieveAlmostPrimeBound_def]
  refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) ?_)
  calc (3 * k ^ 2 + 4 * k + 4) / 2
      ≤ 3 * k ^ 2 + 4 * k + 4 := Nat.div_le_self _ 2
    _ < 2 ^ (k + 3) := three_mul_sq_add_lt_two_pow k
    _ ≤ 2 ^ (20 * k + 40 + 1) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Roughness prime-factor multiplicity bound: if $N \ge 1$, every prime $p \mid N$ satisfies
$z \le p$ for some $z > 1$, and $N < z^{r + 1}$, then $\Omega(N) \le r$. -/
theorem cardFactors_le_of_prime_dvd_ge {N r : ℕ} {z : ℝ} (hN1 : 1 ≤ N) (hz : 1 < z)
    (hpz : ∀ p : ℕ, p.Prime → p ∣ N → z ≤ (p : ℝ)) (hNz : (N : ℝ) < z ^ (r + 1)) :
    ArithmeticFunction.cardFactors N ≤ r := by
  by_contra hgt
  have hge : r + 1 ≤ ArithmeticFunction.cardFactors N := by omega
  have hpow_le : z ^ (r + 1) ≤ (N : ℝ) := by
    calc z ^ (r + 1)
        ≤ z ^ ArithmeticFunction.cardFactors N := pow_le_pow_right₀ hz.le hge
      _ = z ^ ∑ p ∈ N.primeFactors, N.factorization p := by
          rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
            Nat.support_factorization]
      _ = ∏ p ∈ N.primeFactors, z ^ (N.factorization p) :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p) := by
          gcongr with p hp
          exact hpz p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      _ = (N : ℝ) := by
          have hN0 : N ≠ 0 := by omega
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hN0).symm
  linarith

end PaperLib.Nat

namespace PaperLib.Int

open _root_.Int

section PreSieveAndMertens

private lemma int_dvd_sub_of_modEq {m a b : ℕ} (h : a ≡ b [MOD m]) :
    (m : ℤ) ∣ ((a : ℤ) - (b : ℤ)) :=
  dvd_sub_comm.mp (Nat.modEq_iff_dvd.mp h)

private lemma exists_crt_avoid_finset {k : ℕ} {a b : Fin k → ℤ}
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i)) :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∃ r : ℕ, ∀ p ∈ T, ∀ (m : ℤ) (i : Fin k),
        ¬ (p : ℤ) ∣ (a i * ((∏ q ∈ T, q : ℕ) * m + (r : ℤ)) + b i) := by
  intro T; induction T using Finset.induction_on with
  | empty => intro _; exact ⟨0, by simp⟩
  | @insert p T hpT ih =>
    intro hT
    have hp : p.Prime := hT p (Finset.mem_insert_self p T)
    obtain ⟨r₁, hr₁⟩ := ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨n_p, hn_p⟩ := hadm p hp
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    let r_p : ℕ := (n_p % (p : ℤ)).toNat
    have hrp_coe : (r_p : ℤ) = n_p % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg n_p hp_pos.ne')
    let M : ℕ := ∏ q ∈ T, q
    have hcop : Nat.Coprime p M := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hT q (Finset.mem_insert_of_mem hq))).mpr (by rintro rfl; exact hpT hq)
    let c := Nat.chineseRemainder hcop r_p r₁
    refine ⟨c.1, fun q hq m i hdvd ↦ ?_⟩
    rw [Finset.prod_insert hpT, Nat.cast_mul, mul_assoc] at hdvd
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · have hdiff : (q : ℤ) ∣ ((c.1 : ℤ) - (r_p : ℤ)) := int_dvd_sub_of_modEq c.2.1
      have hdvd_rp : (q : ℤ) ∣ (a i * (r_p : ℤ) + b i) := by
        have h1 := dvd_sub (dvd_sub hdvd (dvd_mul_right (q : ℤ) (a i * ((M : ℤ) * m))))
          (hdiff.mul_left (a i))
        rwa [show a i * ((q : ℤ) * ((M : ℤ) * m) + (c.1 : ℤ)) + b i -
            (q : ℤ) * (a i * ((M : ℤ) * m)) - a i * ((c.1 : ℤ) - (r_p : ℤ)) =
          a i * (r_p : ℤ) + b i by ring] at h1
      rw [hrp_coe, Int.emod_def] at hdvd_rp
      have h2 := dvd_add hdvd_rp (dvd_mul_right (q : ℤ) (a i * (n_p / (q : ℤ))))
      rw [show a i * (n_p - (q : ℤ) * (n_p / (q : ℤ))) + b i +
          (q : ℤ) * (a i * (n_p / (q : ℤ))) = a i * n_p + b i by ring] at h2
      exact hn_p i h2
    · have hdiff : (q : ℤ) ∣ ((c.1 : ℤ) - (r₁ : ℤ)) :=
        int_dvd_sub_of_modEq (c.2.2.of_dvd (Finset.dvd_prod_of_mem id hqT))
      have hdvd_r1 : (q : ℤ) ∣ (a i * ((M : ℤ) * ((p : ℤ) * m) + (r₁ : ℤ)) + b i) := by
        have h1 := dvd_sub hdvd (hdiff.mul_left (a i))
        rwa [show a i * ((p : ℤ) * ((M : ℤ) * m) + (c.1 : ℤ)) + b i -
            a i * ((c.1 : ℤ) - (r₁ : ℤ)) =
          a i * ((M : ℤ) * ((p : ℤ) * m) + (r₁ : ℤ)) + b i by ring] at h1
      exact hr₁ q hqT ((p : ℤ) * m) i hdvd_r1

private lemma exists_preSieve_progression {k : ℕ} {a b : Fin k → ℤ}
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i)) (w₀ : ℕ) :
    let W := ∏ p ∈ (Finset.range w₀).filter Nat.Prime, p
    1 ≤ W ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ n₀ ≤ W ∧
      ∀ p : ℕ, p.Prime → p < w₀ → ∀ (m : ℤ) (i : Fin k),
        ¬ (p : ℤ) ∣ (a i * ((W : ℤ) * m + (n₀ : ℤ)) + b i) := by
  intro W
  have hW_pos : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2.ne_zero)
  obtain ⟨r, hr⟩ := exists_crt_avoid_finset hadm ((Finset.range w₀).filter Nat.Prime)
    fun _ hp ↦ (Finset.mem_filter.mp hp).2
  let n₀ : ℕ := if r % W = 0 then W else r % W
  have hn₀_range : 1 ≤ n₀ ∧ n₀ ≤ W := by
    dsimp [n₀]; split_ifs with h0
    · exact ⟨hW_pos, le_rfl⟩
    · have := Nat.mod_lt r hW_pos; omega
  have hmodEq : n₀ ≡ r [MOD W] := by
    rw [Nat.ModEq]; dsimp [n₀]; split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_mod r W
  obtain ⟨q₀, hq₀⟩ := int_dvd_sub_of_modEq hmodEq
  refine ⟨hW_pos, n₀, hn₀_range.1, hn₀_range.2, fun p hp hpw m i hdvd ↦ ?_⟩
  rw [show (W : ℤ) * m + (n₀ : ℤ) = (W : ℤ) * (m + q₀) + (r : ℤ) by linarith] at hdvd
  exact hr p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpw, hp⟩) (m + q₀) i hdvd

private lemma shifted_linearFormSolutionCount_le {k w₀ p : ℕ} {a b : Fin k → ℤ}
    (ha : ∀ i : Fin k, 0 < a i) (haw : ∀ i : Fin k, (a i).natAbs < w₀)
    (hp : p.Prime) (hwp : w₀ ≤ p) (n₀ : ℕ) :
    let W := ∏ q ∈ (Finset.range w₀).filter Nat.Prime, q
    linearFormSolutionCount k (fun i ↦ a i * (W : ℤ)) (fun i ↦ a i * (n₀ : ℤ) + b i) p ≤ k := by
  intro W; have : Fact p.Prime := ⟨hp⟩; rw [linearFormSolutionCount_eq_card_zmod]
  let a' : Fin k → ℤ := fun i ↦ a i * (W : ℤ)
  let b' : Fin k → ℤ := fun i ↦ a i * (n₀ : ℤ) + b i
  have ha'_ne : ∀ i : Fin k, (a' i : ZMod p) ≠ 0 := fun i h0 ↦ by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0) with hpa | hpW
    · have := Nat.le_of_dvd (Int.natAbs_pos.mpr (ha i).ne') (Int.natCast_dvd.mp hpa)
      have := haw i; omega
    · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp (Int.natCast_dvd_natCast.mp hpW)
      have hqm := Finset.mem_filter.mp hq
      have := ((hqm.2.dvd_iff_eq hp.ne_one).mp hpq).symm
      have := Finset.mem_range.mp hqm.1; omega
  have hsub : (Finset.univ.filter fun x : ZMod p ↦
      ∏ i : Fin k, ((a' i : ZMod p) * x + (b' i : ZMod p)) = 0) ⊆
      Finset.univ.image fun i : Fin k ↦ -((b' i : ZMod p) * (a' i : ZMod p)⁻¹) := by
    intro x hx; obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    have hmul : (a' i : ZMod p) * x = -(b' i : ZMod p) := eq_neg_of_add_eq_zero_left hi
    calc -((b' i : ZMod p) * (a' i : ZMod p)⁻¹) = (-(b' i : ZMod p)) * (a' i : ZMod p)⁻¹ := by ring
      _ = ((a' i : ZMod p) * x) * (a' i : ZMod p)⁻¹ := by rw [hmul]
      _ = x := by rw [mul_comm (a' i : ZMod p) x, mul_assoc, mul_inv_cancel₀ (ha'_ne i), mul_one]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma log_inv_one_sub_div_le {p k r : ℕ} (hk1 : 1 ≤ k) (h2kp : 2 * k ≤ p) (hrk : r ≤ k) :
    Real.log ((1 - (r : ℝ) / (p : ℝ))⁻¹) ≤
      (k : ℝ) * (1 / (p : ℝ)) + 2 * (k : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h2k : 2 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2kp
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hr_r : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  have hpk_pos : (0 : ℝ) < (p : ℝ) - (k : ℝ) := by linarith
  have hpr_pos : (0 : ℝ) < (p : ℝ) - (r : ℝ) := by linarith
  have hr_pos : 0 < 1 - (r : ℝ) / (p : ℝ) := by
    rw [sub_pos, div_lt_one hp_pos]; exact_mod_cast (by omega : r < p)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
  have hdiff1 : (1 - (r : ℝ) / (p : ℝ))⁻¹ - 1 = (r : ℝ) / ((p : ℝ) - (r : ℝ)) := by
    have := hp_pos.ne'; have := hpr_pos.ne'; have := hr_pos.ne'; field_simp; ring
  have hstep1 : (r : ℝ) / ((p : ℝ) - (r : ℝ)) ≤ (k : ℝ) / ((p : ℝ) - (k : ℝ)) :=
    div_le_div₀ (Nat.cast_nonneg k) hr_r hpk_pos (sub_le_sub_left hr_r _)
  have hdiff2 : (k : ℝ) / ((p : ℝ) - (k : ℝ)) - (k : ℝ) * (1 / (p : ℝ)) =
      (k : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - (k : ℝ))) := by
    have := hp_pos.ne'; have := hpk_pos.ne'; field_simp; ring
  have hstep2 : (k : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - (k : ℝ))) ≤
      2 * (k : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
    rw [mul_one_div, div_le_div_iff₀ (mul_pos hp_pos hpk_pos) (sq_pos_of_pos hp_pos)]
    have hnonneg : 0 ≤ (k : ℝ) ^ 2 * (p : ℝ) * ((p : ℝ) - 2 * (k : ℝ)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hp_pos.le) (by linarith)
    linarith
  linarith

private lemma sum_primes_log_inv_one_sub_linearFormNu_le {k w₀ : ℕ} (hk1 : 1 ≤ k) (hw₀ : 4 ≤ w₀)
    (h2kw₀ : 2 * k ≤ w₀) {a' b' : Fin k → ℤ}
    (hρ : ∀ p : ℕ, p.Prime → w₀ ≤ p → linearFormSolutionCount k a' b' p ≤ k)
    {u v : ℝ} (hwu : (w₀ : ℝ) ≤ u) (huv : u ≤ v) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < v) :
    (∑ p ∈ Q, Real.log ((1 - linearFormNu k a' b' p)⁻¹)) ≤
      (k : ℝ) * Real.log (Real.log v / Real.log u) +
        (31 * (k : ℝ) + 16 * (k : ℝ) ^ 2) / Real.log ((w₀ : ℝ) - 1) := by
  have hw₀_r : (4 : ℝ) ≤ w₀ := by exact_mod_cast hw₀
  have hu_pos : 0 < u := by linarith
  have hw1_gt_exp : Real.exp 1 < (w₀ : ℝ) - 1 := by linarith [Real.exp_one_lt_d9]
  have hlog_w1_gt1 : 1 < Real.log ((w₀ : ℝ) - 1) := by
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hw1_gt_exp
  have hlog_w1_pos : 0 < Real.log ((w₀ : ℝ) - 1) := zero_lt_one.trans hlog_w1_gt1
  have hlog_u1_ge : Real.log ((w₀ : ℝ) - 1) ≤ Real.log (u - 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_u1_pos : 0 < Real.log (u - 1) := hlog_w1_pos.trans_le hlog_u1_ge
  have hlog_u_pos : 0 < Real.log u :=
    hlog_u1_pos.trans (Real.log_lt_log (by linarith) (by linarith))
  have hlog_v_ge : Real.log u ≤ Real.log v := Real.log_le_log hu_pos huv
  have hterm : (∑ p ∈ Q, Real.log ((1 - linearFormNu k a' b' p)⁻¹)) ≤
      (k : ℝ) * (∑ p ∈ Q, 1 / (p : ℝ)) + 2 * (k : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases hQ p hp with ⟨hp_pr, hup, _⟩
    have hwp : w₀ ≤ p := by exact_mod_cast (hwu.trans hup)
    rw [linearFormNu_apply, ite_eq_right_iff.mpr (hp_pr.ne_zero · |>.elim)]
    exact log_inv_one_sub_div_le hk1 (h2kw₀.trans hwp) (hρ p hp_pr hwp)
  have hsub_mertens : Q ⊆ Nat.primesLE ⌊v⌋₊ \ Nat.primesLE ⌊u - 1⌋₊ := fun p hp ↦ by
    rcases hQ p hp with ⟨hp_pr, hup, hpv⟩
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    refine ⟨⟨Nat.le_floor hpv.le, hp_pr⟩, fun ⟨hle, _⟩ ↦ ?_⟩
    linarith [((Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith)) : (p : ℝ) ≤ u - 1)]
  have hsub_le : Nat.primesLE ⌊u - 1⌋₊ ⊆ Nat.primesLE ⌊v⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono (by linarith)), hp.2⟩
  have hsum_inv : (∑ p ∈ Q, 1 / (p : ℝ)) ≤
      EulerProduct.mertensSecondSum v - EulerProduct.mertensSecondSum (u - 1) := by
    calc (∑ p ∈ Q, 1 / (p : ℝ))
        ≤ ∑ p ∈ Nat.primesLE ⌊v⌋₊ \ Nat.primesLE ⌊u - 1⌋₊, 1 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_mertens fun _ _ _ ↦ by positivity
      _ = EulerProduct.mertensSecondSum v - EulerProduct.mertensSecondSum (u - 1) := by
          rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
            Finset.sum_sdiff_eq_sub hsub_le]
  have hm_v :=
    (abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (by linarith : (2 : ℝ) ≤ v))).2
  have hm_u1 :=
    (abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (by linarith : (2 : ℝ) ≤ u - 1))).1
  have hlog_u_diff : Real.log u - Real.log (u - 1) ≤ 1 / ((w₀ : ℝ) - 1) := by
    have hu1_ne : u - 1 ≠ 0 := by linarith
    calc Real.log u - Real.log (u - 1)
        = Real.log (u / (u - 1)) := (Real.log_div hu_pos.ne' hu1_ne).symm
      _ ≤ u / (u - 1) - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (by linarith))
      _ = 1 / (u - 1) := by field_simp; ring
      _ ≤ 1 / ((w₀ : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hlog_ratio : Real.log (Real.log v / Real.log (u - 1)) ≤
      Real.log (Real.log v / Real.log u) + 1 / Real.log ((w₀ : ℝ) - 1) := by
    have hsplit : Real.log v / Real.log (u - 1) =
        (Real.log v / Real.log u) * (Real.log u / Real.log (u - 1)) := by
      have := hlog_u_pos.ne'; have := hlog_u1_pos.ne'; field_simp
    rw [hsplit, Real.log_mul (div_pos (hlog_u_pos.trans_le hlog_v_ge) hlog_u_pos).ne'
      (div_pos hlog_u_pos hlog_u1_pos).ne']
    have hstep : Real.log (Real.log u / Real.log (u - 1)) ≤ 1 / Real.log ((w₀ : ℝ) - 1) := by
      calc Real.log (Real.log u / Real.log (u - 1))
          ≤ Real.log u / Real.log (u - 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hlog_u_pos hlog_u1_pos)
        _ = (Real.log u - Real.log (u - 1)) / Real.log (u - 1) := by
            have := hlog_u1_pos.ne'; field_simp
        _ ≤ (1 / ((w₀ : ℝ) - 1)) / Real.log ((w₀ : ℝ) - 1) :=
            div_le_div₀ (one_div_nonneg.mpr (by linarith)) hlog_u_diff hlog_w1_pos hlog_u1_ge
        _ ≤ 1 / Real.log ((w₀ : ℝ) - 1) :=
            div_le_div_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hlog_w1_pos.le
    linarith
  have hsum_sq : (∑ p ∈ Q, 1 / (p : ℝ) ^ 2) ≤ 8 / Real.log ((w₀ : ℝ) - 1) := by
    have h1 : (∑ p ∈ Q, 1 / (p : ℝ) ^ 2) =
        ∑ p ∈ Q, if p.Prime ∧ (w₀ : ℝ) - 1 < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 :=
      Finset.sum_congr rfl fun p hp ↦ by rw [ite_eq_left ⟨(hQ p hp).1, by linarith [(hQ p hp).2.1]⟩]
    have h2 : (∑ p ∈ Q, if p.Prime ∧ (w₀ : ℝ) - 1 < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) ≤
        4 * Real.log 4 / (((w₀ : ℝ) - 1) * Real.log ((w₀ : ℝ) - 1)) :=
      ((EulerProduct.summable_prime_gt_one_div_sq ((w₀ : ℝ) - 1)).sum_le_tsum Q
        (fun _ _ ↦ by split_ifs <;> positivity)).trans
        (EulerProduct.tsum_prime_gt_one_div_sq_le hw1_gt_exp)
    have hlog4_le2 : Real.log 4 ≤ 2 := by
      have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have h3 : 4 * Real.log 4 / (((w₀ : ℝ) - 1) * Real.log ((w₀ : ℝ) - 1)) ≤
        8 / Real.log ((w₀ : ℝ) - 1) := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) hlog_w1_pos) hlog_w1_pos]; nlinarith
    linarith
  have h15_v : 15 / Real.log v ≤ 15 / Real.log ((w₀ : ℝ) - 1) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hlog_w1_pos
      (hlog_u1_ge.trans ((Real.log_le_log (by linarith) (by linarith)).trans hlog_v_ge)))
      (by norm_num : (0 : ℝ) ≤ 15)
  have h15_u : 15 / Real.log (u - 1) ≤ 15 / Real.log ((w₀ : ℝ) - 1) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hlog_w1_pos hlog_u1_ge) (by norm_num : (0 : ℝ) ≤ 15)
  have hlog_div := Real.log_div (hlog_u_pos.trans_le hlog_v_ge).ne' hlog_u1_pos.ne'
  have hsum_inv_bound : (∑ p ∈ Q, 1 / (p : ℝ)) ≤
      Real.log (Real.log v / Real.log u) + 31 / Real.log ((w₀ : ℝ) - 1) := by
    have : 1 / Real.log ((w₀ : ℝ) - 1) + 15 / Real.log ((w₀ : ℝ) - 1) +
        15 / Real.log ((w₀ : ℝ) - 1) = 31 / Real.log ((w₀ : ℝ) - 1) := by ring
    linarith
  have hk_mul := mul_le_mul_of_nonneg_left hsum_inv_bound (Nat.cast_nonneg k)
  have hk2_mul := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2)
  have hcomb : (k : ℝ) * (Real.log (Real.log v / Real.log u) + 31 / Real.log ((w₀ : ℝ) - 1)) +
      2 * (k : ℝ) ^ 2 * (8 / Real.log ((w₀ : ℝ) - 1)) =
      (k : ℝ) * Real.log (Real.log v / Real.log u) +
        (31 * (k : ℝ) + 16 * (k : ℝ) ^ 2) / Real.log ((w₀ : ℝ) - 1) := by ring
  linarith

private lemma prod_one_sub_linearFormNu_inv_le {k w₀ : ℕ} (hk1 : 1 ≤ k) (hw₀ : 4 ≤ w₀)
    (h2kw₀ : 2 * k ≤ w₀)
    (hk_err : (31 * (k : ℝ) + 16 * (k : ℝ) ^ 2) / Real.log ((w₀ : ℝ) - 1) ≤ Real.log 2)
    {a' b' : Fin k → ℤ}
    (hρ : ∀ p : ℕ, p.Prime → w₀ ≤ p → linearFormSolutionCount k a' b' p ≤ k)
    {u v : ℝ} (hwu : (w₀ : ℝ) ≤ u) (huv : u ≤ v) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < v) :
    (∏ p ∈ Q, (1 - linearFormNu k a' b' p)⁻¹) ≤ 2 * (Real.log v / Real.log u) ^ k := by
  have hw₀_r : (4 : ℝ) ≤ w₀ := by exact_mod_cast hw₀
  have hu_pos : 0 < u := by linarith
  have hlog_u_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hlog_v_ge : Real.log u ≤ Real.log v := Real.log_le_log hu_pos huv
  have hdiv_pos : 0 < Real.log v / Real.log u := div_pos (hlog_u_pos.trans_le hlog_v_ge) hlog_u_pos
  have hfac_pos : ∀ p ∈ Q, 0 < (1 - linearFormNu k a' b' p)⁻¹ := fun p hp ↦ by
    rcases hQ p hp with ⟨hp_pr, hup, _⟩
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
    have hwp : w₀ ≤ p := by exact_mod_cast (hwu.trans hup)
    have hρp := hρ p hp_pr hwp
    have hltp : linearFormSolutionCount k a' b' p < p := by have := h2kw₀.trans hwp; omega
    rw [linearFormNu_apply, ite_eq_right_iff.mpr (hp_pr.ne_zero · |>.elim)]
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one hp_pos).mpr (by exact_mod_cast hltp)))
  calc (∏ p ∈ Q, (1 - linearFormNu k a' b' p)⁻¹)
      = Real.exp (∑ p ∈ Q, Real.log ((1 - linearFormNu k a' b' p)⁻¹)) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun p hp ↦ (Real.exp_log (hfac_pos p hp)).symm
    _ ≤ Real.exp ((k : ℝ) * Real.log (Real.log v / Real.log u) +
          (31 * (k : ℝ) + 16 * (k : ℝ) ^ 2) / Real.log ((w₀ : ℝ) - 1)) :=
        Real.exp_le_exp.mpr (sum_primes_log_inv_one_sub_linearFormNu_le hk1 hw₀ h2kw₀ hρ hwu huv hQ)
    _ ≤ Real.exp ((k : ℝ) * Real.log (Real.log v / Real.log u) + Real.log 2) :=
        Real.exp_le_exp.mpr (add_le_add le_rfl hk_err)
    _ = 2 * (Real.log v / Real.log u) ^ k := by
        rw [Real.exp_add, Real.exp_log two_pos, Real.exp_nat_mul, Real.exp_log hdiv_pos, mul_comm]

private lemma finset_prod_rpow_nonneg (s : Finset ℕ) (r : ℝ) :
    (∏ p ∈ s, (p : ℝ)) ^ r = ∏ p ∈ s, (p : ℝ) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      Real.mul_rpow (Nat.cast_nonneg p) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _), ih]

private lemma linearFormSolutionCount_le_rpow_quarter_of_dvd {k w₀ P d : ℕ} (hP : Squarefree P)
    (hw₀_k4 : k ^ 4 < w₀) (hP_ge : ∀ p ∈ P.primeFactors, w₀ ≤ p) {a' b' : Fin k → ℤ}
    (hρ : ∀ p : ℕ, p.Prime → w₀ ≤ p → linearFormSolutionCount k a' b' p ≤ k) (hdP : d ∣ P) :
    (linearFormSolutionCount k a' b' d : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
  have hd_sq : Squarefree d := hP.squarefree_of_dvd hdP
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  have hprod_ρ : linearFormSolutionCount k a' b' d =
      ∏ p ∈ d.primeFactors, linearFormSolutionCount k a' b' p := by
    have heq := ((isMultiplicative_linearFormNu k a' b').isMultiplicativeOnDivisors
      P).eq_prod_primeFactors hP hdP
    simp only [linearFormNu_apply, hd0, ↓reduceIte] at heq
    rw [Finset.prod_congr rfl (fun p hp ↦ ite_eq_right
      (Nat.prime_of_mem_primeFactors hp).ne_zero), div_eq_iff (Nat.cast_ne_zero.mpr hd0)] at heq
    have hprod_d : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast Nat.prod_primeFactors_of_squarefree hd_sq
    rw [Finset.prod_div_distrib, hprod_d, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd0),
      ← Nat.cast_prod] at heq
    exact Nat.cast_injective heq
  have hd_rpow : (d : ℝ) ^ ((1 : ℝ) / 4) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ ((1 : ℝ) / 4) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sq, Nat.cast_prod]
    exact finset_prod_rpow_nonneg d.primeFactors ((1 : ℝ) / 4)
  rw [hprod_ρ, Nat.cast_prod, hd_rpow]; gcongr with p hp
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hwp : w₀ ≤ p := hP_ge p (Nat.mem_primeFactors.mpr
    ⟨hp_pr, (Nat.dvd_of_mem_primeFactors hp).trans hdP, hP.ne_zero⟩)
  have hk4_le : (k : ℝ) ^ (4 : ℝ) ≤ (p : ℝ) := by norm_cast; omega
  calc (linearFormSolutionCount k a' b' p : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hρ p hp_pr hwp)
    _ = ((k : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
    _ ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hk4_le (by norm_num)

end PreSieveAndMertens

section MainTheorem

private lemma tendsto_log_pow_div_rpow_atTop {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ α) Filter.atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_rpow_atTop hα)).congr fun x ↦ by simp
  · have h1 := ((isLittleO_log_rpow_atTop (div_pos hα
      (Nat.cast_pos.mpr hk))).tendsto_div_nhds_zero).pow k
    rw [zero_pow hk.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (α / (k : ℝ))) k, ← Real.rpow_mul hx.le]
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; congr 2; field_simp

private lemma tendsto_rpow_div_self_div_log_pow_atTop {β : ℝ} (hβ : β < 1) (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ β / (x / (Real.log x) ^ k)) Filter.atTop (nhds 0) := by
  refine (tendsto_log_pow_div_rpow_atTop (sub_pos.mpr hβ) k).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have := hx.ne'; have := (Real.rpow_pos_of_pos hx β).ne'
  rw [Real.rpow_sub hx, Real.rpow_one]; field_simp

private lemma tendsto_self_div_log_pow_atTop (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ x / (Real.log x) ^ k) Filter.atTop Filter.atTop := by
  have hnhds : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ (1 : ℝ))
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_log_pow_div_rpow_atTop zero_lt_one k) ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) k) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) 1)
  refine hnhds.inv_tendsto_nhdsGT_zero.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with _ _
  rw [Pi.inv_apply, Real.rpow_one, inv_div]

private lemma linearForms_pushforward_siftedSum_le {k M P : ℕ} {a' b' : Fin k → ℤ} :
    let F : ℕ → ℕ := fun m ↦ (∏ i : Fin k, (a' i * (m : ℤ) + b' i)).natAbs
    let N : ℕ := (Finset.Icc 1 M).sup F
    let wt : ℕ → ℝ := fun u ↦ (((Finset.Icc 1 M).filter fun m : ℕ ↦ F m = u).card : ℝ)
    (Finset.Icc 1 N).siftedSum wt (Nat.gcd · P) ≤
      (((Finset.Icc 1 M).filter fun m : ℕ ↦ Nat.Coprime (F m) P).card : ℝ) := by
  intro F N wt; rw [Finset.siftedSum_def]
  have hfib : (∑ u ∈ Finset.Icc 1 N with u.gcd P = 1, wt u) =
      (((Finset.Icc 1 M).filter fun m : ℕ ↦
        1 ≤ F m ∧ F m ≤ N ∧ Nat.Coprime (F m) P).card : ℝ) := by
    dsimp [wt]; rw [← Nat.cast_sum, ← Finset.card_biUnion]
    · congr 2; ext m
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Nat.Coprime]
      exact ⟨fun ⟨_, ⟨⟨hu1, huN⟩, hugcd⟩, hmIcc, hFu⟩ ↦ ⟨hmIcc, hFu ▸ hu1, hFu ▸ huN, hFu ▸ hugcd⟩,
        fun ⟨hmIcc, hF1, hFN, hFgcd⟩ ↦ ⟨F m, ⟨⟨hF1, hFN⟩, hFgcd⟩, ⟨hmIcc, rfl⟩⟩⟩
    · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
        hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)
  rw [hfib, Nat.cast_le]
  exact Finset.card_le_card fun m hm ↦
    let ⟨hmIcc, _, _, hcop⟩ := Finset.mem_filter.mp hm; Finset.mem_filter.mpr ⟨hmIcc, hcop⟩

private lemma linearForms_pushforward_divisor_sum_sub_le {k M d : ℕ} (hd1 : 1 ≤ d)
    {a' b' : Fin k → ℤ} (ha' : ∀ i : Fin k, 0 < a' i) :
    let F : ℕ → ℕ := fun m ↦ (∏ i : Fin k, (a' i * (m : ℤ) + b' i)).natAbs
    let N : ℕ := (Finset.Icc 1 M).sup F
    let wt : ℕ → ℝ := fun u ↦ (((Finset.Icc 1 M).filter fun m : ℕ ↦ F m = u).card : ℝ)
    |(∑ u ∈ Finset.Icc 1 N with d ∣ u, wt u) -
        (linearFormSolutionCount k a' b' d : ℝ) / (d : ℝ) * (M : ℝ)| ≤
      (k : ℝ) + (linearFormSolutionCount k a' b' d : ℝ) := by
  intro F N wt
  have hfib : (∑ u ∈ Finset.Icc 1 N with d ∣ u, wt u) =
      (((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m).card : ℝ) := by
    dsimp [wt]; rw [← Nat.cast_sum, ← Finset.card_biUnion]
    · congr 2; ext m
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨_, ⟨⟨hu1, _⟩, hud⟩, hmIcc, hFu⟩ ↦ ⟨hmIcc, hFu ▸ hu1, hFu ▸ hud⟩,
        fun ⟨hmIcc, hF1, hFd⟩ ↦
          ⟨F m, ⟨⟨hF1, Finset.le_sup (Finset.mem_Icc.mpr hmIcc)⟩, hFd⟩, ⟨hmIcc, rfl⟩⟩⟩
    · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
        hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)
  have hcong_eq : linearFormsCongruenceCount k a' b' (M : ℝ) d =
      ((Finset.Icc 1 M).filter fun m : ℕ ↦ d ∣ F m).card := by
    rw [linearFormsCongruenceCount_def, Nat.floor_natCast]; congr 2; ext m
    dsimp [F]; simp only [← Int.dvd_iff_emod_eq_zero, Int.natCast_dvd]
  have hle_cong : ((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m).card ≤
      linearFormsCongruenceCount k a' b' (M : ℝ) d := by
    rw [hcong_eq]; exact Finset.card_le_card fun m hm ↦
      let ⟨hm1, _, hm2⟩ := Finset.mem_filter.mp hm; Finset.mem_filter.mpr ⟨hm1, hm2⟩
  have hcong_le : linearFormsCongruenceCount k a' b' (M : ℝ) d ≤
      ((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m).card + k := by
    rw [hcong_eq]
    have hsub : ((Finset.Icc 1 M).filter fun m : ℕ ↦ d ∣ F m) ⊆
        ((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m) ∪
          Finset.univ.image fun i : Fin k ↦ ((-b' i) / a' i).toNat := by
      intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmIcc, hdF⟩; rw [Finset.mem_union]
      by_cases hF0 : F m = 0
      · right; obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (Int.natAbs_eq_zero.mp hF0)
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rw [show ((-b' i) / a' i) = (m : ℤ) from by
          rw [← eq_neg_of_add_eq_zero_left hi, Int.mul_ediv_cancel_left _ (ha' i).ne'],
          Int.toNat_natCast]
      · left; exact Finset.mem_filter.mpr ⟨hmIcc, Nat.pos_of_ne_zero hF0, hdF⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _))
  have hmert := abs_linearFormsCongruenceCount_sub_le k a' b' (Nat.cast_nonneg M) hd1
  rw [hfib]
  have hdiff1 : |(((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m).card : ℝ) -
      (linearFormsCongruenceCount k a' b' (M : ℝ) d : ℝ)| ≤ (k : ℝ) := by
    rw [abs_le]; constructor <;>
      linarith [show (((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m).card : ℝ) ≤
        (linearFormsCongruenceCount k a' b' (M : ℝ) d : ℝ) by exact_mod_cast hle_cong,
        show (linearFormsCongruenceCount k a' b' (M : ℝ) d : ℝ) ≤
        (((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m).card : ℝ) + (k : ℝ) by
        exact_mod_cast hcong_le]
  calc |(((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m).card : ℝ) -
        (linearFormSolutionCount k a' b' d : ℝ) / (d : ℝ) * (M : ℝ)|
      = |((((Finset.Icc 1 M).filter fun m : ℕ ↦ 1 ≤ F m ∧ d ∣ F m).card : ℝ) -
          (linearFormsCongruenceCount k a' b' (M : ℝ) d : ℝ)) +
          ((linearFormsCongruenceCount k a' b' (M : ℝ) d : ℝ) -
          ((M : ℝ) / (d : ℝ)) * (linearFormSolutionCount k a' b' d : ℝ))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hdiff1 hmert)

private lemma preSieve_coprime_card_le_almostPrimeTupleCount {k W n₀ w₀ rk M : ℕ}
    (hW_pos : 1 ≤ W) (hrk_pos : 0 < rk) {a b : Fin k → ℤ} (ha : ∀ i : Fin k, 0 < a i)
    (hn₀_avoid : ∀ p : ℕ, p.Prime → p < w₀ → ∀ (m : ℤ) (i : Fin k),
      ¬ (p : ℤ) ∣ (a i * ((W : ℤ) * m + (n₀ : ℤ)) + b i))
    {x z CL : ℝ} (hx1 : 1 < x) (hz2 : 2 ≤ z) (hz_rk : z = x ^ ((1 : ℝ) / (rk : ℝ)))
    (hzCL : CL ≤ z) (hCL : ∀ i : Fin k, ((a i).natAbs : ℝ) + ((b i).natAbs : ℝ) ≤ CL - 1)
    (hM_le : (M : ℝ) ≤ (x - (n₀ : ℝ)) / (W : ℝ)) :
    let a' : Fin k → ℤ := fun i ↦ a i * (W : ℤ)
    let b' : Fin k → ℤ := fun i ↦ a i * (n₀ : ℤ) + b i
    let F : ℕ → ℕ := fun m ↦ (∏ i : Fin k, (a' i * (m : ℤ) + b' i)).natAbs
    let P : ℕ := ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ w₀ ≤ p ∧ (p : ℝ) < z), p
    let m₁ : ℕ := max 1 (Finset.univ.sup fun i : Fin k ↦ (b' i).natAbs + 1)
    (((Finset.Icc 1 M).filter fun m : ℕ ↦ Nat.Coprime (F m) P).card : ℝ) -
      (m₁ : ℝ) ≤ (almostPrimeTupleCount k a b rk x : ℝ) := by
  intro a' b' F P m₁
  have ha' : ∀ i : Fin k, 0 < a' i := fun i ↦ mul_pos (ha i) (by exact_mod_cast hW_pos)
  have hinj : (((Finset.Icc 1 M).filter fun m : ℕ ↦ m₁ ≤ m ∧ Nat.Coprime (F m) P).card : ℝ) ≤
      (almostPrimeTupleCount k a b rk x : ℝ) := by
    rw [almostPrimeTupleCount_def, Nat.cast_le]
    refine Finset.card_le_card_of_injOn (fun m ↦ W * m + n₀) (fun m hm ↦ ?_)
      (fun _ _ _ _ heq ↦ mul_left_cancel₀ (by omega : W ≠ 0) (Nat.add_right_cancel heq))
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hm₁, hcop⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm_pos, hmM⟩
    rw [Finset.mem_coe, mem_almostPrimeTupleFinset_iff]
    have hn_le : W * m + n₀ ≤ ⌊x⌋₊ := by
      refine Nat.le_floor ?_
      have hm_r : (m : ℝ) ≤ (x - (n₀ : ℝ)) / (W : ℝ) := (Nat.cast_le.mpr hmM).trans hM_le
      rw [le_div_iff₀ (by exact_mod_cast hW_pos)] at hm_r; push_cast; linarith
    refine ⟨⟨Nat.le_add_right_of_le (Nat.mul_pos hW_pos hm_pos), hn_le⟩, fun i ↦ ?_⟩
    have hval_eq : a i * ((W * m + n₀ : ℕ) : ℤ) + b i = a' i * (m : ℤ) + b' i := by
      dsimp [a', b']; ring
    have hval_pos : 0 < a' i * (m : ℤ) + b' i := by
      have hb'_le : ((b' i).natAbs : ℤ) < (m : ℤ) := by
        have := (Finset.le_sup (f := fun j : Fin k ↦ (b' j).natAbs + 1)
          (Finset.mem_univ i)).trans (le_max_right 1 _)
        exact_mod_cast (by omega : (b' i).natAbs < m)
      have : (1 : ℤ) ≤ a' i := ha' i; have : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
      have : |b' i| = ((b' i).natAbs : ℤ) := Int.abs_eq_natAbs (b' i)
      nlinarith [neg_abs_le (b' i)]
    rw [hval_eq]
    refine ⟨hval_pos, PaperLib.Nat.cardFactors_le_of_prime_dvd_ge (z := z)
      (Int.natAbs_pos.mpr hval_pos.ne') (by linarith) (fun p hp hpdvd ↦ ?_) ?_⟩
    · by_contra hlt_z; push Not at hlt_z
      have hwp : w₀ ≤ p := by
        by_contra hlt_w₀; push Not at hlt_w₀
        have hpdvd_z : (p : ℤ) ∣ a i * ((W : ℤ) * (m : ℤ) + (n₀ : ℤ)) + b i := by
          rw [show a i * ((W : ℤ) * (m : ℤ) + (n₀ : ℤ)) + b i = a' i * (m : ℤ) + b' i by
            dsimp [a', b']; ring]
          exact Int.natCast_dvd.mpr hpdvd
        exact hn₀_avoid p hp hlt_w₀ (m : ℤ) i hpdvd_z
      have hpP : p ∣ P := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hlt_z.le, hp⟩, hwp, hlt_z⟩)
      have hpF : p ∣ F m := by
        dsimp [F]; rw [← Int.natCast_dvd] at hpdvd ⊢
        exact dvd_trans hpdvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpF hpP)
    · have hcast_abs : (((a' i * (m : ℤ) + b' i).natAbs : ℕ) : ℝ) =
          (a i : ℝ) * ((W * m + n₀ : ℕ) : ℝ) + (b i : ℝ) := by
        have hreal : (((a' i * (m : ℤ) + b' i).natAbs : ℤ) : ℝ) =
            ((a' i * (m : ℤ) + b' i : ℤ) : ℝ) :=
          congrArg Int.cast (Int.natAbs_of_nonneg hval_pos.le)
        simpa only [Int.cast_natCast, ← hval_eq, Int.cast_add, Int.cast_mul] using hreal
      rw [hcast_abs]
      have hn_r : ((W * m + n₀ : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr hn_le).trans (Nat.floor_le (by linarith))
      have hai_le : (a i : ℝ) ≤ ((a i).natAbs : ℕ) := by
        simpa using (Int.cast_le (R := ℝ)).mpr (Int.le_natAbs (a := a i))
      have hbi_le : (b i : ℝ) ≤ ((b i).natAbs : ℕ) := by
        simpa using (Int.cast_le (R := ℝ)).mpr (Int.le_natAbs (a := b i))
      have hsup_le := hCL i
      have hval_le_CLx : (a i : ℝ) * ((W * m + n₀ : ℕ) : ℝ) + (b i : ℝ) ≤ (CL - 1) * x := by
        nlinarith [show (0 : ℝ) < (a i : ℝ) by exact_mod_cast ha i,
          show (0 : ℝ) ≤ ((a i).natAbs : ℝ) by positivity,
          show (0 : ℝ) ≤ ((b i).natAbs : ℝ) by positivity]
      have hz_pow : z ^ (rk + 1) = x * z := by
        rw [pow_succ]; congr 1; rw [hz_rk, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        have : (rk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrk_pos.ne'
        rw [show (1 : ℝ) / (rk : ℝ) * (rk : ℝ) = 1 by field_simp, Real.rpow_one]
      have hCLx_le : CL * x ≤ x * z := by
        have : CL * x ≤ z * x := mul_le_mul_of_nonneg_right hzCL (by linarith)
        linarith [mul_comm z x]
      rw [hz_pow]; linarith
  have hsplit_card : ((Finset.Icc 1 M).filter fun m : ℕ ↦ Nat.Coprime (F m) P).card ≤
      ((Finset.Icc 1 M).filter fun m : ℕ ↦ m₁ ≤ m ∧ Nat.Coprime (F m) P).card + m₁ := by
    have hsub : ((Finset.Icc 1 M).filter fun m : ℕ ↦ Nat.Coprime (F m) P) ⊆
        ((Finset.Icc 1 M).filter fun m : ℕ ↦ m₁ ≤ m ∧ Nat.Coprime (F m) P) ∪ Finset.Icc 1 m₁ := by
      intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmIcc, hcop⟩
      rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, _⟩; rw [Finset.mem_union]
      by_cases hge : m₁ ≤ m
      · exact Or.inl (Finset.mem_filter.mpr ⟨hmIcc, hge, hcop⟩)
      · exact Or.inr (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (by simp) _))
  linarith [show (((Finset.Icc 1 M).filter fun m : ℕ ↦ Nat.Coprime (F m) P).card : ℝ) ≤
    (((Finset.Icc 1 M).filter fun m : ℕ ↦ m₁ ≤ m ∧ Nat.Coprime (F m) P).card : ℝ) + (m₁ : ℝ) by
    exact_mod_cast hsplit_card]

/-- **Unconditional Rosser–Iwaniec beta-sieve almost-prime $k$-tuple theorem**: for any $k \ge 1$
and any $k$-tuple of integer linear forms $L_i(n) = a_i n + b_i$ with $a_i > 0$ and no fixed
prime divisor, there exists $c > 0$ such that for all sufficiently large $x \in \mathbb{R}$,
$\mathcal{A}_{20 k + 40}(a, b; x) \ge c \cdot x / (\log x)^k$. -/
theorem exists_almostPrimeTupleCount_betaSieve_ge {k : ℕ} (hk : 1 ≤ k) {a b : Fin k → ℤ}
    (ha : ∀ i : Fin k, 0 < a i)
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop,
      c * (x / (Real.log x) ^ k) ≤
        (almostPrimeTupleCount k a b (PaperLib.Nat.betaSieveAlmostPrimeBound k) x : ℝ) := by
  -- Step 1: Choose the pre-sieve cutoff `w₀` and shifted linear forms `a' m + b'`.
  let aSup : ℕ := Finset.univ.sup fun i : Fin k ↦ (a i).natAbs
  let numErr : ℝ := 31 * (k : ℝ) + 16 * (k : ℝ) ^ 2
  let wExp : ℕ := ⌈Real.exp (numErr / Real.log 2)⌉₊ + 2
  let w₀ : ℕ := max (max (k ^ 4 + 1) (aSup + 1)) (max 4 wExp)
  have hw₀_ge4 : 4 ≤ w₀ := (le_max_left 4 wExp).trans (le_max_right _ _)
  have hw₀_k4 : k ^ 4 < w₀ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hw₀_a : ∀ i : Fin k, (a i).natAbs < w₀ := fun i ↦ by
    have := Finset.le_sup (f := fun j : Fin k ↦ (a j).natAbs) (Finset.mem_univ i)
    have : aSup + 1 ≤ w₀ := (le_max_right (k ^ 4 + 1) (aSup + 1)).trans (le_max_left _ _); omega
  have hk_err : (31 * (k : ℝ) + 16 * (k : ℝ) ^ 2) / Real.log ((w₀ : ℝ) - 1) ≤ Real.log 2 := by
    have hw_gt : (⌈Real.exp (numErr / Real.log 2)⌉₊ : ℝ) + 2 ≤ (w₀ : ℝ) := by
      have hwExp_le : wExp ≤ w₀ := (le_max_right 4 wExp).trans (le_max_right _ _)
      dsimp [wExp] at hwExp_le; exact_mod_cast hwExp_le
    have hexp_lt : Real.exp (numErr / Real.log 2) < (w₀ : ℝ) - 1 := by
      linarith [Nat.le_ceil (Real.exp (numErr / Real.log 2))]
    have hlog_gt : numErr / Real.log 2 < Real.log ((w₀ : ℝ) - 1) := by
      rw [← Real.log_exp (numErr / Real.log 2)]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    change numErr / Real.log ((w₀ : ℝ) - 1) ≤ Real.log 2
    rw [div_le_iff₀ (lt_of_le_of_lt (by dsimp [numErr]; positivity) hlog_gt)]
    rw [div_lt_iff₀ (Real.log_pos one_lt_two)] at hlog_gt
    nlinarith [Real.log_pos one_lt_two]
  obtain ⟨hW_pos, n₀, _, hn₀_le, hn₀_avoid⟩ := exists_preSieve_progression hadm w₀
  let W : ℕ := ∏ p ∈ (Finset.range w₀).filter Nat.Prime, p
  let a' : Fin k → ℤ := fun i ↦ a i * (W : ℤ)
  let b' : Fin k → ℤ := fun i ↦ a i * (n₀ : ℤ) + b i
  have ha' : ∀ i : Fin k, 0 < a' i := fun i ↦ mul_pos (ha i) (by exact_mod_cast hW_pos)
  have hρ_le : ∀ p : ℕ, p.Prime → w₀ ≤ p → linearFormSolutionCount k a' b' p ≤ k :=
    fun p hp hwp ↦ shifted_linearFormSolutionCount_le ha hw₀_a hp hwp n₀
  -- Step 2: Fix sieve parameters `r_k = 2s` and asymptotic error thresholds in `x`.
  let rk : ℕ := PaperLib.Nat.betaSieveAlmostPrimeBound k
  have hrk_pos : 0 < rk := PaperLib.Nat.betaSieveAlmostPrimeBound_pos k
  let s : ℝ := 10 * (k : ℝ) + 20
  have hrk_s : (rk : ℝ) = 2 * s := by
    dsimp [rk, s]; rw [PaperLib.Nat.betaSieveAlmostPrimeBound_def]; push_cast; ring
  have hw₀_r : (4 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀_ge4
  have hlogw₀_pos : 0 < Real.log (w₀ : ℝ) := Real.log_pos (by linarith)
  let c₀ : ℝ := (Real.log (w₀ : ℝ)) ^ k / 2
  let cMain : ℝ := c₀ * (rk : ℝ) ^ k / (4 * (W : ℝ))
  have hcMain_pos : 0 < cMain := by positivity
  let m₁ : ℕ := max 1 (Finset.univ.sup fun i : Fin k ↦ (b' i).natAbs + 1)
  let CL : ℝ := ((Finset.univ.sup fun i : Fin k ↦ (a i).natAbs + (b i).natAbs) + 1 : ℕ)
  refine ⟨cMain / 2, half_pos hcMain_pos, ?_⟩
  have hev_z :=
    (tendsto_rpow_atTop (by positivity : 0 < (1 : ℝ) / (rk : ℝ))).eventually_ge_atTop (w₀ : ℝ)
  have hev_CL :=
    (tendsto_rpow_atTop (by positivity : 0 < (1 : ℝ) / (rk : ℝ))).eventually_ge_atTop CL
  have hev_err1 : ∀ᶠ x : ℝ in Filter.atTop,
      ((m₁ : ℝ) + (k : ℝ) * x ^ ((1 : ℝ) / 2) + x ^ ((5 : ℝ) / 8)) /
        (x / (Real.log x) ^ k) ≤ cMain / 2 := by
    have hsum := (((tendsto_rpow_div_self_div_log_pow_atTop (by norm_num : (0 : ℝ) < 1) k).const_mul
      (m₁ : ℝ)).add ((tendsto_rpow_div_self_div_log_pow_atTop (by norm_num : (1 / 2 : ℝ) < 1)
      k).const_mul (k : ℝ))).add
      (tendsto_rpow_div_self_div_log_pow_atTop (by norm_num : (5 / 8 : ℝ) < 1) k)
    simp only [mul_zero, zero_add] at hsum
    refine (hsum.eventually (Iic_mem_nhds (half_pos hcMain_pos))).mono fun x hx ↦ ?_
    rwa [show ((m₁ : ℝ) + (k : ℝ) * x ^ ((1 : ℝ) / 2) + x ^ ((5 : ℝ) / 8)) /
        (x / (Real.log x) ^ k) =
        (m₁ : ℝ) * (x ^ (0 : ℝ) / (x / (Real.log x) ^ k)) +
        (k : ℝ) * (x ^ ((1 : ℝ) / 2) / (x / (Real.log x) ^ k)) +
        x ^ ((5 : ℝ) / 8) / (x / (Real.log x) ^ k) by rw [Real.rpow_zero]; ring]
  filter_upwards [Filter.eventually_ge_atTop (2 * ((W : ℝ) + (n₀ : ℝ))),
    Filter.eventually_gt_atTop (1 : ℝ), hev_z, hev_CL, hev_err1,
    (tendsto_self_div_log_pow_atTop k).eventually_gt_atTop 0] with
    x hxW hx1 hzw₀ hzCL herr1 hratio_pos
  -- Step 3: Verify the one-sided dimension hypothesis `IsOneSidedSieveDimension` and Euler bound.
  let z : ℝ := x ^ ((1 : ℝ) / (rk : ℝ))
  let D : ℝ := z ^ s
  have hz_ge2 : 2 ≤ z := by linarith [show (2 : ℝ) ≤ (w₀ : ℝ) by linarith]
  have hD_eq : D = x ^ ((1 : ℝ) / 2) := by
    have hs_ne : s ≠ 0 := by dsimp [s]; positivity
    dsimp [D, z]; rw [← Real.rpow_mul (by linarith), hrk_s]; congr 1; field_simp [hs_ne]
  let SP : Finset ℕ := (Nat.primesLE ⌊z⌋₊).filter fun p : ℕ ↦ w₀ ≤ p ∧ (p : ℝ) < z
  let P : ℕ := ∏ p ∈ SP, p
  have hSP_prime : ∀ p ∈ SP, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hP_sq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (hSP_prime p hp) (hSP_prime q hq)).mpr hne)) fun p hp ↦ (hSP_prime p hp).squarefree
  have hP_pf : P.primeFactors = SP := Nat.primeFactors_prod hSP_prime
  have hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z := fun p hp ↦ by
    rw [hP_pf] at hp; exact (Finset.mem_filter.mp hp).2.2
  have hP_ge : ∀ p ∈ P.primeFactors, w₀ ≤ p := fun p hp ↦ by
    rw [hP_pf] at hp; exact (Finset.mem_filter.mp hp).2.1
  have h2k_le_w₀ : 2 * k ≤ w₀ := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · omega
    · have : 2 * k ≤ k ^ 4 := calc 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        _ = k ^ 2 := (sq k).symm
        _ ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
  let g : ℕ → ℝ := fun d ↦ linearFormNu k a' b' d
  have hdim : Nat.IsOneSidedSieveDimension P g (k : ℝ) 2 := by
    refine ⟨by exact_mod_cast hk, by norm_num,
      (isMultiplicative_linearFormNu k a' b').isMultiplicativeOnDivisors P,
      fun p hp ↦ ?_, fun w v hw hwv ↦ ?_⟩
    · have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hkp : k < p := by have := h2k_le_w₀.trans (hP_ge p hp); omega
      simp only [g, linearFormNu_apply, hp_pr.ne_zero, ↓reduceIte]
      exact ⟨by positivity, (div_lt_one (by exact_mod_cast hp_pr.pos)).mpr
        (Nat.cast_lt.mpr ((hρ_le p hp_pr (hP_ge p hp)).trans_lt hkp))⟩
    · let Q := P.primeFactors.filter fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < v
      have hQ : ∀ p ∈ Q, p.Prime ∧ max (w₀ : ℝ) w ≤ (p : ℝ) ∧ (p : ℝ) < v := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hwp, hpv⟩
        exact ⟨Nat.prime_of_mem_primeFactors hpP, max_le (Nat.cast_le.mpr (hP_ge p hpP)) hwp, hpv⟩
      by_cases hQv : max (w₀ : ℝ) w ≤ v
      · rw [Real.rpow_natCast]
        refine (prod_one_sub_linearFormNu_inv_le hk hw₀_ge4 h2k_le_w₀ hk_err hρ_le
          (le_max_left _ _) hQv hQ).trans ?_
        have hdiv_le : Real.log v / Real.log (max (w₀ : ℝ) w) ≤ Real.log v / Real.log w :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by linarith : (1 : ℝ) ≤ v))
            (Real.log_pos (by linarith : (1 : ℝ) < w))
            (Real.log_le_log (by linarith : (0 : ℝ) < w) (le_max_right _ _))
        have hdiv_nn : 0 ≤ Real.log v / Real.log (max (w₀ : ℝ) w) :=
          div_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ v))
            (Real.log_nonneg ((by linarith : (1 : ℝ) ≤ w).trans (le_max_right _ _)))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdiv_nn hdiv_le k) (by norm_num)
      · have hQ_empty : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          let ⟨_, hup, hpv⟩ := hQ p hp; hQv (hup.trans hpv.le)
        change ∏ p ∈ Q, (1 - g p)⁻¹ ≤ 2 * (Real.log v / Real.log w) ^ (k : ℝ)
        rw [hQ_empty, Finset.prod_empty, Real.rpow_natCast]
        have hdiv1 : 1 ≤ Real.log v / Real.log w :=
          (one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) hwv)
        nlinarith [(one_le_pow₀ hdiv1 : 1 ≤ (Real.log v / Real.log w) ^ k)]
  have hprod_lower : c₀ / (Real.log z) ^ k ≤ ∏ p ∈ P.primeFactors, (1 - g p) := by
    have hQ : ∀ p ∈ P.primeFactors, p.Prime ∧ (w₀ : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z :=
      fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, Nat.cast_le.mpr (hP_ge p hp), hpz p hp⟩
    have hinv_le := prod_one_sub_linearFormNu_inv_le hk hw₀_ge4 h2k_le_w₀ hk_err
      hρ_le le_rfl hzw₀ hQ
    have hprod_pos : 0 < ∏ p ∈ P.primeFactors, (1 - g p) :=
      Finset.prod_pos fun p hp ↦ sub_pos.mpr (hdim.2.2.2.1 p hp).2
    rw [Finset.prod_inv_distrib] at hinv_le
    rw [div_le_iff₀ (pow_pos (Real.log_pos (by linarith)) k)]
    have hmul := mul_le_mul_of_nonneg_left hinv_le hprod_pos.le
    rw [mul_inv_cancel₀ hprod_pos.ne', div_pow] at hmul
    have h1 := mul_le_mul_of_nonneg_right hmul (pow_pos hlogw₀_pos k).le
    have hcancel : (∏ p ∈ P.primeFactors, (1 - g p)) *
        (2 * ((Real.log z) ^ k / (Real.log (w₀ : ℝ)) ^ k)) * (Real.log (w₀ : ℝ)) ^ k =
        2 * ((∏ p ∈ P.primeFactors, (1 - g p)) * (Real.log z) ^ k) := by
      have : (Real.log (w₀ : ℝ)) ^ k ≠ 0 := (pow_pos hlogw₀_pos k).ne'; field_simp
    dsimp [c₀]; linarith [h1, hcancel]
  -- Step 4: Apply the lower-bound beta-sieve Fundamental Lemma and bound main and error terms.
  let M : ℕ := ⌊(x - (n₀ : ℝ)) / (W : ℝ)⌋₊
  let F : ℕ → ℕ := fun m ↦ (∏ i : Fin k, (a' i * (m : ℤ) + b' i)).natAbs
  let N : ℕ := (Finset.Icc 1 M).sup F
  let wt : ℕ → ℝ := fun u ↦ (((Finset.Icc 1 M).filter fun m : ℕ ↦ F m = u).card : ℝ)
  have hsieve := Finset.betaSieve_lower_le_siftedSum_Icc (a := wt) (N := N) hP_sq
    (fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg M) hdim hz_ge2 hpz
    (by dsimp [s]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]) (rfl : z ^ s = D)
  have hexp_bound : (1 / 2 : ℝ) ≤ 1 - Real.exp (9 * (k : ℝ) - s) * (2 : ℝ) ^ 10 := by
    have h21 := Real.exp_le_exp.mpr
      (by dsimp [s]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk] : 9 * (k : ℝ) - s ≤ -21)
    have hexp21 : (2048 : ℝ) ≤ Real.exp 21 := by
      have h := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 21
      rw [← Real.exp_nat_mul, show (21 : ℕ) * (1 : ℝ) = 21 by norm_num] at h
      linarith [show (2048 : ℝ) ≤ (2 : ℝ) ^ 21 by norm_num]
    have : Real.exp (-21) ≤ 1 / 2048 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp21
    linarith
  have hM_ge : x / (2 * (W : ℝ)) ≤ (M : ℝ) := by
    have hW_pos_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
    have : x / (2 * (W : ℝ)) ≤ (x - (n₀ : ℝ)) / (W : ℝ) - 1 := by
      rw [div_sub_one hW_pos_r.ne', div_le_div_iff₀ (by positivity) hW_pos_r]; nlinarith
    linarith [Nat.lt_floor_add_one ((x - (n₀ : ℝ)) / (W : ℝ))]
  have hlogz_eq : Real.log z = Real.log x / (rk : ℝ) := by
    dsimp [z]; rw [Real.log_rpow (by linarith), one_div, mul_comm, div_eq_mul_inv]
  have hmain_ge : cMain * (x / (Real.log x) ^ k) ≤
      (M : ℝ) * (1 - Real.exp (9 * (k : ℝ) - s) * (2 : ℝ) ^ 10) *
        ∏ p ∈ P.primeFactors, (1 - g p) := by
    have hprod_ge2 : c₀ * (rk : ℝ) ^ k / (Real.log x) ^ k ≤ ∏ p ∈ P.primeFactors, (1 - g p) := by
      refine le_trans (le_of_eq ?_) hprod_lower; rw [hlogz_eq, div_pow]; field_simp
    have h1 := mul_le_mul (mul_le_mul hM_ge hexp_bound (by norm_num) (by positivity))
      hprod_ge2 (div_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hx1.le) k)) (by positivity)
    exact (le_of_eq (by dsimp [cMain]; ring)).trans h1
  have hrem_le : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
      |(∑ u ∈ Finset.Icc 1 N with d ∣ u, wt u) - g d * (M : ℝ)|) ≤
      (k : ℝ) * x ^ ((1 : ℝ) / 2) + x ^ ((5 : ℝ) / 8) := by
    have hcard_le : ((P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D)).card : ℝ) ≤ D := by
      have hsub : P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D) ⊆ Finset.Icc 1 ⌊D⌋₊ := fun d hd ↦
        let ⟨hdP, hdD⟩ := Finset.mem_filter.mp hd
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, Nat.le_floor hdD⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans
        (Nat.floor_le (by dsimp [D]; positivity))
    have hterm_le : ∀ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ u ∈ Finset.Icc 1 N with d ∣ u, wt u) - g d * (M : ℝ)| ≤
          (k : ℝ) + x ^ ((1 : ℝ) / 8) := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdP, hdD⟩
      have h1 := linearForms_pushforward_divisor_sum_sub_le (Nat.pos_of_mem_divisors hdP)
        ha' (M := M) (b' := b')
      dsimp [N, wt] at h1 ⊢
      simp only [g, linearFormNu_apply, show d ≠ 0 by have := Nat.pos_of_mem_divisors hdP; omega,
        ↓reduceIte]
      have hρd := (linearFormSolutionCount_le_rpow_quarter_of_dvd hP_sq hw₀_k4 hP_ge
        hρ_le (Nat.dvd_of_mem_divisors hdP)).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg d) hdD (by norm_num))
      have : D ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 8) := by
        rw [hD_eq, ← Real.rpow_mul (by linarith)]; norm_num
      linarith
    calc (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
          |(∑ u ∈ Finset.Icc 1 N with d ∣ u, wt u) - g d * (M : ℝ)|)
        ≤ ∑ _ ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D), ((k : ℝ) + x ^ ((1 : ℝ) / 8)) :=
          Finset.sum_le_sum hterm_le
      _ ≤ D * ((k : ℝ) + x ^ ((1 : ℝ) / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (k : ℝ) * x ^ ((1 : ℝ) / 2) + x ^ ((5 : ℝ) / 8) := by
          rw [hD_eq, mul_add, mul_comm (x ^ ((1 : ℝ) / 2)) (k : ℝ), ← Real.rpow_add (by linarith)]
          norm_num
  have hcount_ge := preSieve_coprime_card_le_almostPrimeTupleCount hW_pos hrk_pos ha hn₀_avoid
    hx1 hz_ge2 rfl hzCL (fun i ↦ by
      have hsup := Finset.le_sup (f := fun j : Fin k ↦ (a j).natAbs + (b j).natAbs)
        (Finset.mem_univ i)
      dsimp [CL]; push_cast; linarith [show ((a i).natAbs : ℝ) + ((b i).natAbs : ℝ) ≤
        ((Finset.univ.sup fun j : Fin k ↦ (a j).natAbs + (b j).natAbs : ℕ) : ℝ) by
        exact_mod_cast hsup])
    (Nat.floor_le (div_nonneg (by linarith) (Nat.cast_nonneg W)))
  have herr_le_half : (m₁ : ℝ) + (k : ℝ) * x ^ ((1 : ℝ) / 2) + x ^ ((5 : ℝ) / 8) ≤
      (cMain / 2) * (x / (Real.log x) ^ k) := (div_le_iff₀ hratio_pos).mp herr1
  have hsift_le :=
    linearForms_pushforward_siftedSum_le (k := k) (M := M) (P := P) (a' := a') (b' := b')
  change cMain / 2 * (x / (Real.log x) ^ k) ≤ (almostPrimeTupleCount k a b rk x : ℝ)
  linarith

/-- Bundled admissibility form of `PaperLib.Int.exists_almostPrimeTupleCount_betaSieve_ge`. -/
theorem IsAdmissibleLinearTuple.exists_almostPrimeTupleCount_betaSieve_ge {k : ℕ} (hk : 1 ≤ k)
    {a b : Fin k → ℤ} (h : IsAdmissibleLinearTuple k a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop,
      c * (x / (Real.log x) ^ k) ≤
        (almostPrimeTupleCount k a b (PaperLib.Nat.betaSieveAlmostPrimeBound k) x : ℝ) :=
  PaperLib.Int.exists_almostPrimeTupleCount_betaSieve_ge hk h.1 h.2

/-- Explicit threshold form of
`PaperLib.Int.IsAdmissibleLinearTuple.exists_almostPrimeTupleCount_betaSieve_ge`: there exist
$c > 0$ and $x_0 \ge 2$ such that
$\mathcal{A}_{20 k + 40}(a, b; x) \ge c \cdot x / (\log x)^k$ for every $x \ge x_0$. -/
theorem IsAdmissibleLinearTuple.exists_threshold_almostPrimeTupleCount_betaSieve_ge {k : ℕ}
    (hk : 1 ≤ k) {a b : Fin k → ℤ} (h : IsAdmissibleLinearTuple k a b) :
    ∃ (c x₀ : ℝ), 0 < c ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      c * (x / (Real.log x) ^ k) ≤
        (almostPrimeTupleCount k a b (PaperLib.Nat.betaSieveAlmostPrimeBound k) x : ℝ) := by
  obtain ⟨c, hc, hev⟩ := IsAdmissibleLinearTuple.exists_almostPrimeTupleCount_betaSieve_ge hk h
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hev
  exact ⟨c, max x₁ 2, hc, le_max_right x₁ 2, fun x hx ↦ hx₁ x ((le_max_left x₁ 2).trans hx)⟩

/-- Upward multiplicity monotonicity: for every $r \ge 20 k + 40$ ($k \ge 1$), an admissible
$k$-tuple has $\mathcal{A}_r(a, b; x) \ge c \cdot x / (\log x)^k$ eventually. -/
theorem exists_almostPrimeTupleCount_ge_of_betaSieve_le {k r : ℕ} (hk : 1 ≤ k)
    (hr : PaperLib.Nat.betaSieveAlmostPrimeBound k ≤ r) {a b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple k a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop,
      c * (x / (Real.log x) ^ k) ≤ (almostPrimeTupleCount k a b r x : ℝ) := by
  obtain ⟨c, hc, hev⟩ := IsAdmissibleLinearTuple.exists_almostPrimeTupleCount_betaSieve_ge hk h
  exact ⟨c, hc, hev.mono fun x hx ↦
    hx.trans (Nat.cast_le.mpr (almostPrimeTupleCount_mono_right hr))⟩

/-- Unbounded almost-prime tuple witness extraction: for every $k \ge 1$, every admissible
$k$-tuple $(a, b)$, and every $N \in \mathbb{N}$, there exists $n > N$ such that $a_i n + b_i > 0$
and $\Omega(|a_i n + b_i|) \le 20 k + 40$ for all $i \in \mathrm{Fin}\,k$. -/
theorem exists_gt_almostPrimeTuple_betaSieve {k : ℕ} (hk : 1 ≤ k) {a b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple k a b) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ i : Fin k, 0 < a i * (n : ℤ) + b i ∧
      ArithmeticFunction.cardFactors (a i * (n : ℤ) + b i).natAbs ≤
        PaperLib.Nat.betaSieveAlmostPrimeBound k := by
  obtain ⟨c, hc, hev⟩ := IsAdmissibleLinearTuple.exists_almostPrimeTupleCount_betaSieve_ge hk h
  have htend : Filter.Tendsto (fun x : ℝ ↦ c * (x / (Real.log x) ^ k)) Filter.atTop Filter.atTop :=
    (tendsto_self_div_log_pow_atTop k).const_mul_atTop hc
  obtain ⟨x, hx_bound, hx_gt⟩ := (hev.and (htend.eventually_gt_atTop (N : ℝ))).exists
  obtain ⟨n, hnN, _, hprop⟩ := exists_gt_of_lt_almostPrimeTupleCount
    (Nat.cast_lt.mp (hx_gt.trans_le hx_bound))
  exact ⟨n, hnN, hprop⟩

/-- Unbundled infinitude of simultaneous $(20 k + 40)$-almost-prime values for admissible linear
$k$-tuples ($k \ge 1$). -/
theorem infinite_almostPrimeTuple_betaSieve {k : ℕ} (hk : 1 ≤ k) {a b : Fin k → ℤ}
    (ha : ∀ i : Fin k, 0 < a i)
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i)) :
    {n : ℕ | ∀ i : Fin k, 0 < a i * (n : ℤ) + b i ∧
      ArithmeticFunction.cardFactors (a i * (n : ℤ) + b i).natAbs ≤
        PaperLib.Nat.betaSieveAlmostPrimeBound k}.Infinite :=
  Set.infinite_of_forall_exists_gt fun N ↦
    let ⟨n, hnN, hprop⟩ := exists_gt_almostPrimeTuple_betaSieve hk ⟨ha, hadm⟩ N
    ⟨n, hprop, hnN⟩

/-- Bundled infinitude of simultaneous $(20 k + 40)$-almost-prime values for admissible linear
$k$-tuples ($k \ge 1$). -/
theorem IsAdmissibleLinearTuple.infinite_almostPrimeTuple_betaSieve {k : ℕ} (hk : 1 ≤ k)
    {a b : Fin k → ℤ} (h : IsAdmissibleLinearTuple k a b) :
    {n : ℕ | ∀ i : Fin k, 0 < a i * (n : ℤ) + b i ∧
      ArithmeticFunction.cardFactors (a i * (n : ℤ) + b i).natAbs ≤
        PaperLib.Nat.betaSieveAlmostPrimeBound k}.Infinite :=
  PaperLib.Int.infinite_almostPrimeTuple_betaSieve hk h.1 h.2

end MainTheorem

section SharpnessAndBaseCase

/-- Necessity of local admissibility: for $k \ge 1$ and any $r \in \mathbb{N}$, the tuple
$L_i(x) = 2^{r + 1} x$ has strictly positive leading coefficients $a_i = 2^{r + 1} > 0$, yet
$\mathcal{A}_r(2^{r + 1}, 0; x) = 0$ for all $x \in \mathbb{R}$. -/
theorem almostPrimeTupleCount_two_pow_mul_eq_zero {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (x : ℝ) :
    almostPrimeTupleCount k (fun _ ↦ (2 : ℤ) ^ (r + 1)) (fun _ ↦ 0) r x = 0 := by
  rw [almostPrimeTupleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro n hn; rw [mem_almostPrimeTupleFinset_iff] at hn
  have hi := (hn.2 ⟨0, hk⟩).2
  have habs : (((2 : ℤ) ^ (r + 1)) * (n : ℤ) + 0).natAbs = 2 ^ (r + 1) * n := by
    rw [add_zero, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; rfl
  rw [habs, ArithmeticFunction.cardFactors_mul (by positivity) (by omega),
    ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two] at hi
  omega

/-- Necessity of positive leading coefficients: for $k \ge 1$ and any $r \in \mathbb{N}$, the
tuple $L_i(x) = -x$ has no fixed prime divisor, yet $\mathcal{A}_r(-1, 0; x) = 0$ for all
$x \in \mathbb{R}$. -/
theorem almostPrimeTupleCount_neg_one_mul_eq_zero {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (x : ℝ) :
    almostPrimeTupleCount k (fun _ ↦ -1) (fun _ ↦ 0) r x = 0 := by
  rw [almostPrimeTupleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro n hn; rw [mem_almostPrimeTupleFinset_iff] at hn
  have hi := (hn.2 ⟨0, hk⟩).1; omega

/-- Single-form prime base case ($k = 1$, $r = 1$): for the identity linear form $L_1(x) = x$,
there exists $c > 0$ such that $\mathcal{A}_1(1, 0; x) \ge c \cdot x / \log x$ eventually as
$x \to \infty$, matching Chebyshev's prime counting lower bound. -/
theorem exists_almostPrimeTupleCount_one_zero_prime_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop,
      c * (x / Real.log x) ≤ (almostPrimeTupleCount 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 x : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / 2, half_pos hlog2, ?_⟩
  have hlog_o := (isLittleO_log_rpow_atTop zero_lt_one).bound
    (show 0 < Real.log 2 / 4 by positivity)
  filter_upwards [Filter.eventually_ge_atTop (16 : ℝ), hlog_o] with x hx16 hlog_x4
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ (Real.log 2 / 4) * x := by
    simpa [Real.norm_of_nonneg hlogx_pos.le, Real.norm_of_nonneg (by linarith : 0 ≤ x)]
      using hlog_x4
  have hlog_mono : Real.log (x + 2) ≤ Real.log x + 1 := by
    have h1 : Real.log ((x + 2) / x) ≤ (x + 2) / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have h2 : (x + 2) / x - 1 ≤ 1 := by
      rw [div_sub_one (by linarith), div_le_one (by linarith)]; linarith
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos two_pos]
  have h16 : 1 + Real.log 2 ≤ (Real.log 2 / 4) * x := by nlinarith
  have hnum_ge : (Real.log 2 / 2) * x ≤ (x - 1) * Real.log 2 - Real.log (x + 2) := by linarith
  have hpi_ge : (Real.log 2 / 2) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hnum_ge hlogx_pos.le).trans
      (Chebyshev.pi_ge' (by linarith : 1 < x))
  have hpi_le_count : Nat.primeCounting ⌊x⌋₊ ≤
      almostPrimeTupleCount 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 x := by
    rw [← Nat.primesLE_card_eq_primeCounting, almostPrimeTupleCount_def]
    refine Finset.card_le_card fun p hp ↦ ?_
    rw [Nat.mem_primesLE] at hp
    rw [mem_almostPrimeTupleFinset_iff, Fin.forall_fin_one]
    simp only [one_mul, add_zero, Int.natAbs_natCast]
    exact ⟨⟨hp.2.one_le, hp.1⟩, by exact_mod_cast hp.2.pos,
      (ArithmeticFunction.cardFactors_apply_prime hp.2).le⟩
  exact hpi_ge.trans (Nat.cast_le.mpr hpi_le_count)

end SharpnessAndBaseCase

end PaperLib.Int
