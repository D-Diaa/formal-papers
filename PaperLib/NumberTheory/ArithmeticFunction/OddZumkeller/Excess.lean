module

public import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Asymptotics

import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.BaseSubsetSum
import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.PrimePowSum
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution

/-!
# Shifted-Prime Excess Lower Bound for Minimal Abundant Consecutive Prime Products

Under standard Lean axioms, analytic lower bound on the divisor excess
$E(A_k) = (\sigma_1(A_k) - 2 A_k) / 2$ of the minimal abundant consecutive prime product
$A_k = \prod_{j=k}^{f(k)} p_j$: every prime $q \in [p_k, p_{f(k)}]$ dividing $p + 1$ for some
prime $p \in [p_k, p_{f(k)}]$ divides $E(A_k)$, and combining Chebyshev's $\vartheta$ estimate,
the prime-modulus Bombieri–Vinogradov theorem, Brun–Titchmarsh, and Mertens' first theorem gives
$\sum_q \log q \ge p_k / 10$, hence $\exp(p_k / 10) \le E(A_k)$ for all sufficiently large $k$.

## Main declarations

- `Nat.four_dvd_sigma_one_consecPrimeProd_zumkellerEndIndex`,
  `Nat.even_sigma_one_consecPrimeProd_zumkellerEndIndex`,
  `Nat.excess_pos_consecPrimeProd_zumkellerEndIndex`:
  divisibility by $4$, parity, and strict positivity of the divisor excess of $A_k$ for all
  $k \ge 1$.
- `Nat.exists_exp_le_excess_consecPrimeProd_zumkellerEndIndex`:
  for all sufficiently large $k$, $\exp(p_k / 10) \le (\sigma_1(A_k) - 2 A_k) / 2$.
-/

@[expose] public section

namespace Nat

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ### Divisibility of $E(A_k)$ by Shifted-Prime Factors -/

section ExcessDivisibility

private theorem strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- For `1 ≤ k`, `4 ∣ σ 1 (consecPrimeProd k (zumkellerEndIndex k))`. -/
theorem four_dvd_sigma_one_consecPrimeProd_zumkellerEndIndex {k : ℕ} (hk : 1 ≤ k) :
    4 ∣ σ 1 (consecPrimeProd k (zumkellerEndIndex k)) := by
  set f := zumkellerEndIndex k
  have hkf : k < f := lt_zumkellerEndIndex hk
  rw [sigma_one_consecPrimeProd]
  have hmem1 : k ∈ Icc k f := mem_Icc.mpr ⟨le_rfl, hkf.le⟩
  have hmem2 : f ∈ (Icc k f).erase k := mem_erase.mpr ⟨ne_of_gt hkf, mem_Icc.mpr ⟨hkf.le, le_rfl⟩⟩
  rw [← mul_prod_erase _ _ hmem1, ← mul_prod_erase _ _ hmem2]
  have hp_odd : ∀ j : ℕ, 1 ≤ j → 2 ∣ Nat.nth Nat.Prime j + 1 := fun j hj ↦ by
    have hgt : 2 < Nat.nth Nat.Prime j :=
      Nat.nth_prime_zero_eq_two ▸ strictMono_nth_prime (by omega)
    rcases (Nat.prime_nth_prime j).odd_of_ne_two (by omega) with ⟨r, hr⟩
    exact ⟨r + 1, by omega⟩
  rcases hp_odd k hk with ⟨a, ha⟩
  rcases hp_odd f (by omega) with ⟨b, hb⟩
  exact ⟨a * b * ∏ j ∈ ((Icc k f).erase k).erase f, (Nat.nth Nat.Prime j + 1), by
    rw [ha, hb]; ring⟩

/-- For `1 ≤ k`, `σ 1 (consecPrimeProd k (zumkellerEndIndex k))` is even. -/
theorem even_sigma_one_consecPrimeProd_zumkellerEndIndex {k : ℕ} (hk : 1 ≤ k) :
    Even (σ 1 (consecPrimeProd k (zumkellerEndIndex k))) := by
  rcases four_dvd_sigma_one_consecPrimeProd_zumkellerEndIndex hk with ⟨t, ht⟩
  exact ⟨2 * t, by omega⟩

/-- For `1 ≤ k`, the half-excess `E = (σ 1 A_k - 2 * A_k) / 2` satisfies `1 ≤ E` and
`2 * E = σ 1 A_k - 2 * A_k`. -/
theorem excess_pos_consecPrimeProd_zumkellerEndIndex {k : ℕ} (hk : 1 ≤ k) :
    let A := consecPrimeProd k (zumkellerEndIndex k)
    let E := (σ 1 A - 2 * A) / 2
    1 ≤ E ∧ 2 * E = σ 1 A - 2 * A := by
  dsimp only
  have hAb := two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex k
  rcases four_dvd_sigma_one_consecPrimeProd_zumkellerEndIndex hk with ⟨t, ht⟩
  rcases consecPrimeProd_odd hk (zumkellerEndIndex k) with ⟨r, hr⟩
  omega

private theorem dvd_excess_of_mem_primesInIcc_dvd_succ {k p q : ℕ} (hk : 1 ≤ k)
    (hp : p ∈ primesInIcc (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (zumkellerEndIndex k)))
    (hq : q ∈ primesInIcc (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (zumkellerEndIndex k)))
    (hdvd : q ∣ p + 1) :
    q ∣ (σ 1 (consecPrimeProd k (zumkellerEndIndex k)) -
      2 * consecPrimeProd k (zumkellerEndIndex k)) / 2 := by
  set f := zumkellerEndIndex k
  set A := consecPrimeProd k f
  set E := (σ 1 A - 2 * A) / 2
  have hidx_of : ∀ r ∈ primesInIcc (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime f),
      Nat.count Nat.Prime r ∈ Icc k f := fun r hr ↦ by
    rcases mem_primesInIcc.mp hr with ⟨h1, h2, hpr⟩
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have : r < Nat.nth Nat.Prime k := (Nat.nth_count hpr).symm ▸ strictMono_nth_prime hlt
      omega
    · by_contra hgt; push Not at hgt
      have : Nat.nth Nat.Prime f < r := (Nat.nth_count hpr).symm ▸ strictMono_nth_prime hgt
      omega
  have hq_pr : q.Prime := (mem_primesInIcc.mp hq).2.2
  have hq_dvd_A : q ∣ A := by
    rw [show A = ∏ j ∈ Icc k f, Nat.nth Nat.Prime j from consecPrimeProd_def k f]
    simpa only [Nat.nth_count hq_pr] using
      Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (hidx_of q hq)
  have hp1_dvd_σA : p + 1 ∣ σ 1 A := by
    have hppr : p.Prime := (mem_primesInIcc.mp hp).2.2
    rw [show σ 1 A = ∏ j ∈ Icc k f, (Nat.nth Nat.Prime j + 1) from sigma_one_consecPrimeProd k f]
    simpa only [Nat.nth_count hppr] using
      Finset.dvd_prod_of_mem (fun j ↦ Nat.nth Nat.Prime j + 1) (hidx_of p hp)
  have hq_dvd_σA : q ∣ σ 1 A := hdvd.trans hp1_dvd_σA
  have h2E : 2 * E = σ 1 A - 2 * A := (excess_pos_consecPrimeProd_zumkellerEndIndex hk).2
  have hq_dvd_2E : q ∣ 2 * E := by
    rw [h2E]; exact Nat.dvd_sub hq_dvd_σA (dvd_mul_of_dvd_right hq_dvd_A 2)
  have hq_ne2 : q ≠ 2 := by
    have h3 : 3 ≤ Nat.nth Nat.Prime k :=
      Nat.nth_prime_one_eq_three ▸ strictMono_nth_prime.monotone hk
    have := (mem_primesInIcc.mp hq).1; omega
  have hcop : Nat.Coprime q 2 := hq_pr.coprime_iff_not_dvd.mpr fun h ↦
    hq_ne2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq_pr.ne_one)
  exact hcop.dvd_of_dvd_mul_left hq_dvd_2E

private theorem sum_log_shiftedPrimeFactors_le_log_excess {k : ℕ} (hk : 1 ≤ k) :
    let P := Nat.nth Nat.Prime k
    let Pf := Nat.nth Nat.Prime (zumkellerEndIndex k)
    let Q_set := (primesInIcc P Pf).filter (fun q ↦ ∃ p ∈ primesInIcc P Pf, q ∣ p + 1)
    let A := consecPrimeProd k (zumkellerEndIndex k)
    let E := (σ 1 A - 2 * A) / 2
    ∑ q ∈ Q_set, Real.log (q : ℝ) ≤ Real.log (E : ℝ) := by
  dsimp only
  set P := Nat.nth Nat.Prime k
  set Pf := Nat.nth Nat.Prime (zumkellerEndIndex k)
  set Q_set := (primesInIcc P Pf).filter (fun q ↦ ∃ p ∈ primesInIcc P Pf, q ∣ p + 1)
  set A := consecPrimeProd k (zumkellerEndIndex k)
  set E := (σ 1 A - 2 * A) / 2
  have hE_pos : 1 ≤ E := (excess_pos_consecPrimeProd_zumkellerEndIndex hk).1
  have hprod_dvd : (∏ q ∈ Q_set, q) ∣ E := by
    refine Finset.prod_primes_dvd E (fun q hq ↦ (mem_primesInIcc.mp (mem_filter.mp hq).1).2.2.prime)
      fun q hq ↦ ?_
    rcases mem_filter.mp hq with ⟨hqI, p, hpI, hdvd⟩
    exact dvd_excess_of_mem_primesInIcc_dvd_succ hk hpI hqI hdvd
  have hprod_pos : 0 < ∏ q ∈ Q_set, q :=
    prod_pos fun q hq ↦ (mem_primesInIcc.mp (mem_filter.mp hq).1).2.2.pos
  have hprod_le : ∏ q ∈ Q_set, q ≤ E := Nat.le_of_dvd (by omega) hprod_dvd
  have hlog_prod : ∑ q ∈ Q_set, Real.log (q : ℝ) = Real.log ((∏ q ∈ Q_set, q : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun q hq ↦
      Nat.cast_ne_zero.mpr (mem_primesInIcc.mp (mem_filter.mp hq).1).2.2.ne_zero]
  rw [hlog_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hprod_le)

end ExcessDivisibility

/-! ### Elementary Series and Shifted-Prime Counting Helpers -/

section AnalyticShiftBounds

private theorem log_ge_106_of_exp_ee80 {P : ℕ} (hP : Real.exp (Real.exp 80) ≤ (P : ℝ)) :
    (10 ^ 6 : ℝ) ≤ Real.log (P : ℝ) ∧ Real.exp 100 ≤ (P : ℝ) := by
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP
  have hlog_ee : Real.exp 80 ≤ Real.log (P : ℝ) := by
    rw [← Real.log_exp (Real.exp 80)]; exact Real.log_le_log (Real.exp_pos _) hP
  have he80 : (10 ^ 6 : ℝ) ≤ Real.exp 80 := by
    have := Real.pow_div_factorial_le_exp 80 (by norm_num) 4
    norm_num [Nat.factorial] at this; linarith
  have hlog_106 : (10 ^ 6 : ℝ) ≤ Real.log (P : ℝ) := he80.trans hlog_ee
  exact ⟨hlog_106, by rw [← Real.exp_log hP_pos]; exact Real.exp_le_exp.mpr (by linarith)⟩

private theorem sum_small_primes_S1_le {P Pf : ℕ} {B : ℝ}
    (hx_ge_16 : 16 ≤ (Pf : ℝ)) (hlogx_ge : (500000 : ℝ) ≤ Real.log (Pf : ℝ))
    (hB_ll_le : B * Real.log (Real.log (Pf : ℝ)) ≤ Real.log (Pf : ℝ) / 100000)
    (hQ₁_ge2 : 2 ≤ (Real.log (Pf : ℝ)) ^ B)
    (hQ₁_le_sqrt : (Real.log (Pf : ℝ)) ^ B ≤ √(Pf : ℝ)) :
    ∑ q ∈ (primesLE (P - 1)).filter (fun q : ℕ ↦ (q : ℝ) ≤ (Real.log (Pf : ℝ)) ^ B),
        Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
      (1 / 100 : ℝ) * (Pf : ℝ) := by
  set x : ℝ := (Pf : ℝ)
  set Q₁ : ℝ := (Real.log x) ^ B
  set S₁ := (primesLE (P - 1)).filter (fun q : ℕ ↦ (q : ℝ) ≤ Q₁)
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hpt : ∀ q ∈ S₁,
      Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
        36 * (x / Real.log x) * (Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ)) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqS, hqQ₁⟩
    have hpr : q.Prime := (mem_primesLE.mp hqS).2
    have hq_sqrt : (q : ℝ) ≤ √x := hqQ₁.trans hQ₁_le_sqrt
    have hsq : √x * √x = x := Real.mul_self_sqrt hx_pos.le
    have hsqrt_gt1 : 1 < √x := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have hdiv_ge : √x ≤ x / (q : ℝ) := by rw [le_div_iff₀ (Nat.cast_pos.mpr hpr.pos)]; nlinarith
    have hlog_div : Real.log x / 4 ≤ Real.log (x / (q : ℝ)) := by
      have h1 : Real.log x / 2 ≤ Real.log (x / (q : ℝ)) := by
        rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (by positivity) hdiv_ge
      linarith
    exact log_mul_card_le_bt hpr (by nlinarith) hlog_div hlogx_pos
  have hsub₁ : S₁ ⊆ primesLE ⌊Q₁⌋₊ := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqS, hqQ₁⟩
    exact mem_primesLE.mpr ⟨Nat.le_floor hqQ₁, (mem_primesLE.mp hqS).2⟩
  have hlogQ₁ : Real.log Q₁ = B * Real.log (Real.log x) := Real.log_rpow hlogx_pos B
  calc ∑ q ∈ S₁, Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ)
      ≤ ∑ q ∈ S₁, 36 * (x / Real.log x) * (Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
        sum_le_sum hpt
    _ = 36 * (x / Real.log x) * ∑ q ∈ S₁, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) := (mul_sum ..).symm
    _ ≤ 36 * (x / Real.log x) * ∑ q ∈ primesLE ⌊Q₁⌋₊, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub₁ fun q _ _ ↦ by
          have := Real.log_natCast_nonneg q; positivity) (by positivity)
    _ ≤ 36 * (x / Real.log x) * (Real.log Q₁ + 15) :=
        mul_le_mul_of_nonneg_left (sum_primesLE_log_div_pred_le hQ₁_ge2) (by positivity)
    _ ≤ (1 / 100 : ℝ) * x := by
        rw [hlogQ₁, show 36 * (x / Real.log x) * (B * Real.log (Real.log x) + 15) =
          x * (36 * (B * Real.log (Real.log x) + 15) / Real.log x) by ring]
        have hfrac : 36 * (B * Real.log (Real.log x) + 15) / Real.log x ≤ 1 / 100 := by
          rw [div_le_iff₀ hlogx_pos]; linarith
        nlinarith

private theorem sum_small_primes_S2_le {P Pf : ℕ} {B₀ B C_bv C_pi : ℝ}
    (hB_ge0 : B₀ ≤ B) (hQ₁_ge2 : 2 ≤ (Real.log (Pf : ℝ)) ^ B)
    (hQ₁_le_Q₂ : (Real.log (Pf : ℝ)) ^ B ≤ √(Pf : ℝ) / (Real.log (Pf : ℝ)) ^ B)
    (hlogx_ge : 200 * C_pi + 200 * C_bv + 500000 ≤ Real.log (Pf : ℝ))
    (hC_pi : 0 < C_pi) (hC_bv : 0 < C_bv) (hx_ge_16 : 16 ≤ (Pf : ℝ))
    (hpi : |((Nat.primeCounting ⌊(Pf : ℝ)⌋₊ : ℝ) - (Pf : ℝ) / Real.log (Pf : ℝ))| ≤
      C_pi * (Pf : ℝ) / (Real.log (Pf : ℝ)) ^ 2)
    (hbv : ∑ p ∈ (Ioc 0 ⌊(Pf : ℝ)⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ (Real.log (Pf : ℝ)) ^ B₀ < (p : ℝ) ∧
          (p : ℝ) ≤ √(Pf : ℝ) / (Real.log (Pf : ℝ)) ^ B₀),
        Nat.maxPrimeCountingModError (Pf : ℝ) p ≤
      C_bv * (Pf : ℝ) / (Real.log (Pf : ℝ)) ^ (2 : ℝ)) :
    ∑ q ∈ (primesLE (P - 1)).filter
        (fun q : ℕ ↦ (Real.log (Pf : ℝ)) ^ B < (q : ℝ) ∧
          (q : ℝ) ≤ √(Pf : ℝ) / (Real.log (Pf : ℝ)) ^ B),
        Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
      (59 / 100 : ℝ) * (Pf : ℝ) := by
  set x : ℝ := (Pf : ℝ)
  set Q₁ : ℝ := (Real.log x) ^ B
  set Q₂ : ℝ := √x / Q₁
  set S₂ := (primesLE (P - 1)).filter (fun q : ℕ ↦ Q₁ < (q : ℝ) ∧ (q : ℝ) ≤ Q₂)
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by linarith
  have hQ₁_pos : 0 < Q₁ := by linarith
  have hQ₂_ge2 : 2 ≤ Q₂ := hQ₁_ge2.trans hQ₁_le_Q₂
  have hmain_pt : ∀ q ∈ S₂,
      Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
        Real.log (q : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ((q - 1 : ℕ) : ℝ)) +
          Real.log x * Nat.maxPrimeCountingModError x q := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqS, _, hqQ₂⟩
    have hpr : q.Prime := (mem_primesLE.mp hqS).2
    have hq_le_x : (q : ℝ) ≤ x :=
      (hqQ₂.trans (_root_.div_le_self (Real.sqrt_nonneg x) (by linarith))).trans
        (by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩)
    have herr := (abs_le.mp (Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x
      hpr.one_le (isCoprime_one_left.neg_left : IsCoprime (-1 : ℤ) (q : ℤ)))).2
    rw [Nat.totient_prime hpr] at herr
    have hcnt : (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) / ((q - 1 : ℕ) : ℝ) + Nat.maxPrimeCountingModError x q := by
      have h1 : (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
          (Nat.primeCountingMod x q (-1) : ℝ) := by
        exact_mod_cast card_primesInIcc_dvd_succ_le_primeCountingMod (P := P) (Pf := Pf)
      linarith
    have hlog_le : Real.log (q : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hq_le_x
    calc Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ)
        ≤ Real.log (q : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ((q - 1 : ℕ) : ℝ) +
            Nat.maxPrimeCountingModError x q) :=
          mul_le_mul_of_nonneg_left hcnt (Real.log_natCast_nonneg q)
      _ = Real.log (q : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ((q - 1 : ℕ) : ℝ)) +
            Real.log (q : ℝ) * Nat.maxPrimeCountingModError x q := mul_add ..
      _ ≤ Real.log (q : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ((q - 1 : ℕ) : ℝ)) +
            Real.log x * Nat.maxPrimeCountingModError x q :=
          add_le_add_right (mul_le_mul_of_nonneg_right hlog_le
            (Nat.maxPrimeCountingModError_nonneg x q)) _
  have hpi_hi : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (105 / 100 : ℝ) * (x / Real.log x) := by
    have h1 := (abs_le.mp hpi).2
    have h2 : C_pi * x / (Real.log x) ^ 2 ≤ (5 / 100 : ℝ) * (x / Real.log x) := by
      have hrw : C_pi * x / (Real.log x) ^ 2 = (x / Real.log x) * (C_pi / Real.log x) := by
        field_simp [hlogx_pos.ne']
      rw [hrw, mul_comm (5 / 100 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hlogx_pos]; linarith) (by positivity)
    linarith
  have hmain_sum : ∑ q ∈ S₂, Real.log (q : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ((q - 1 : ℕ) : ℝ)) ≤
      (58 / 100 : ℝ) * x := by
    have hrew : ∑ q ∈ S₂, Real.log (q : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ((q - 1 : ℕ) : ℝ)) =
        (Nat.primeCounting ⌊x⌋₊ : ℝ) * ∑ q ∈ S₂, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    have hS₂_sub : S₂ ⊆ primesLE ⌊Q₂⌋₊ := fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqS, _, hqQ₂⟩
      exact mem_primesLE.mpr ⟨Nat.le_floor hqQ₂, (mem_primesLE.mp hqS).2⟩
    have hlogQ₂_le : Real.log Q₂ ≤ Real.log x / 2 := by
      rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' hQ₁_pos.ne', Real.log_sqrt hx_pos.le]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ Q₁ by linarith)]
    have hsum_le : ∑ q ∈ S₂, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ Real.log x / 2 + 15 :=
      (sum_le_sum_of_subset_of_nonneg hS₂_sub fun q _ _ ↦ by
        have := Real.log_natCast_nonneg q; positivity).trans
        ((sum_primesLE_log_div_pred_le hQ₂_ge2).trans (by linarith))
    calc (Nat.primeCounting ⌊x⌋₊ : ℝ) * ∑ q ∈ S₂, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ)
        ≤ ((105 / 100 : ℝ) * (x / Real.log x)) * (Real.log x / 2 + 15) :=
          mul_le_mul hpi_hi hsum_le
            (sum_nonneg fun q _ ↦ by have := Real.log_natCast_nonneg q; positivity) (by positivity)
      _ = x * ((105 / 200 : ℝ) + (105 / 100) * 15 / Real.log x) := by
          field_simp [hlogx_pos.ne']; ring
      _ ≤ (58 / 100 : ℝ) * x := by
          have h1 : (105 / 100 : ℝ) * 15 / Real.log x ≤ 1 / 100 := by
            rw [div_le_iff₀ hlogx_pos]; linarith
          nlinarith
  have hS₂_sub_bv : S₂ ⊆ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
      p.Prime ∧ (Real.log x) ^ B₀ < (p : ℝ) ∧ (p : ℝ) ≤ √x / (Real.log x) ^ B₀) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqS, hq1, hq2⟩
    have hpr : q.Prime := (mem_primesLE.mp hqS).2
    have hB0_le : (Real.log x) ^ B₀ ≤ Q₁ := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le hB_ge0
    have hQ2_le : Q₂ ≤ √x / (Real.log x) ^ B₀ :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (Real.rpow_pos_of_pos hlogx_pos B₀) hB0_le
    have hq_le_x : (q : ℝ) ≤ x :=
      (hq2.trans (_root_.div_le_self (Real.sqrt_nonneg x) (by linarith))).trans
        (by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, Nat.le_floor hq_le_x⟩, hpr,
      hB0_le.trans_lt hq1, hq2.trans hQ2_le⟩
  have herr_sum : ∑ q ∈ S₂, Real.log x * Nat.maxPrimeCountingModError x q ≤ (1 / 100 : ℝ) * x := by
    rw [← mul_sum]
    calc Real.log x * ∑ q ∈ S₂, Nat.maxPrimeCountingModError x q
        ≤ Real.log x * ∑ q ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
              p.Prime ∧ (Real.log x) ^ B₀ < (p : ℝ) ∧ (p : ℝ) ≤ √x / (Real.log x) ^ B₀),
            Nat.maxPrimeCountingModError x q :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hS₂_sub_bv fun q _ _ ↦
            Nat.maxPrimeCountingModError_nonneg x q) hlogx_pos.le
      _ ≤ Real.log x * (C_bv * x / (Real.log x) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbv hlogx_pos.le
      _ = x * (C_bv / Real.log x) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hlogx_pos.ne']
      _ ≤ (1 / 100 : ℝ) * x := by
          have h1 : C_bv / Real.log x ≤ 1 / 100 := by rw [div_le_iff₀ hlogx_pos]; linarith
          nlinarith
  have hle_sum :
      ∑ q ∈ S₂, Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
        (∑ q ∈ S₂, Real.log (q : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ((q - 1 : ℕ) : ℝ))) +
          ∑ q ∈ S₂, Real.log x * Nat.maxPrimeCountingModError x q :=
    (sum_le_sum hmain_pt).trans_eq sum_add_distrib
  linarith

private theorem sum_small_primes_S3_le {P Pf : ℕ} {B : ℝ}
    (hP_pos : (0 : ℝ) < P) (hlogP_106 : (10 ^ 6 : ℝ) ≤ Real.log (P : ℝ))
    (hPf_lo : Real.exp (-132) * (P : ℝ) ^ 2 ≤ (Pf : ℝ))
    (hPf_hi : (Pf : ℝ) ≤ Real.exp 133 * (P : ℝ) ^ 2)
    (hlogx_ge : (500000 : ℝ) ≤ Real.log (Pf : ℝ))
    (hB_ll_le : B * Real.log (Real.log (Pf : ℝ)) ≤ Real.log (Pf : ℝ) / 100000)
    (hQ₁_pos : 0 < (Real.log (Pf : ℝ)) ^ B)
    (hQ₂_ge2 : 2 ≤ √(Pf : ℝ) / (Real.log (Pf : ℝ)) ^ B) :
    ∑ q ∈ (primesLE (P - 1)).filter
        (fun q : ℕ ↦ √(Pf : ℝ) / (Real.log (Pf : ℝ)) ^ B < (q : ℝ)),
        Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
      (2 / 100 : ℝ) * (Pf : ℝ) := by
  set x : ℝ := (Pf : ℝ)
  set Q₁ : ℝ := (Real.log x) ^ B
  set Q₂ : ℝ := √x / Q₁
  set S₃ := (primesLE (P - 1)).filter (fun q : ℕ ↦ Q₂ < (q : ℝ))
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hPf_lo
  have hlogx_pos : 0 < Real.log x := by linarith
  by_cases hP_le : (P : ℝ) ≤ Q₂
  · have hemp : S₃ = ∅ := eq_empty_of_forall_notMem fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqS, hqQ₂⟩
      have hqP : (q : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast ((mem_primesLE.mp hqS).1.trans (Nat.sub_le P 1))
      linarith
    rw [hemp, sum_empty]; positivity
  · push Not at hP_le
    have hlogx_le_3logP : Real.log x ≤ 3 * Real.log (P : ℝ) := by
      calc Real.log x ≤ Real.log (Real.exp 133 * (P : ℝ) ^ 2) := Real.log_le_log hx_pos hPf_hi
        _ = 133 + 2 * Real.log (P : ℝ) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos hP_pos).ne', Real.log_exp,
              Real.log_pow]; push_cast; ring
        _ ≤ 3 * Real.log (P : ℝ) := by linarith
    have hlog_x_div_P : Real.log x / 4 ≤ Real.log (x / (P : ℝ)) := by
      have hdiv : Real.exp (-132) * (P : ℝ) ≤ x / (P : ℝ) := by
        rw [le_div_iff₀ hP_pos]; linarith [hPf_lo]
      have h1 : Real.log (P : ℝ) - 132 ≤ Real.log (x / (P : ℝ)) := by
        calc Real.log (P : ℝ) - 132 = Real.log (Real.exp (-132) * (P : ℝ)) := by
              rw [Real.log_mul (Real.exp_pos _).ne' hP_pos.ne', Real.log_exp]; ring
          _ ≤ Real.log (x / (P : ℝ)) := Real.log_le_log (by positivity) hdiv
      linarith
    have hP_lt_x : (P : ℝ) < x := by
      have hP200 : Real.exp 200 ≤ (P : ℝ) := by
        rw [← Real.exp_log hP_pos]; exact Real.exp_le_exp.mpr (by linarith)
      have heq : Real.exp (-132) * Real.exp 200 = Real.exp 68 := by rw [← Real.exp_add]; norm_num
      have h2 : (2 : ℝ) ≤ Real.exp (-132) * (P : ℝ) := by
        calc (2 : ℝ) ≤ Real.exp 68 := by linarith [Real.add_one_le_exp (68 : ℝ)]
          _ = Real.exp (-132) * Real.exp 200 := heq.symm
          _ ≤ Real.exp (-132) * (P : ℝ) := mul_le_mul_of_nonneg_left hP200 (Real.exp_pos _).le
      nlinarith
    have hpt : ∀ q ∈ S₃,
        Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
          36 * (x / Real.log x) * (Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ)) := fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqS, _⟩
      have hpr : q.Prime := (mem_primesLE.mp hqS).2
      have hq_le_P : (q : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast ((mem_primesLE.mp hqS).1.trans (Nat.sub_le P 1))
      have hdiv_pos : (0 : ℝ) < x / (P : ℝ) := _root_.div_pos hx_pos hP_pos
      have hlog_div : Real.log x / 4 ≤ Real.log (x / (q : ℝ)) :=
        hlog_x_div_P.trans (Real.log_le_log hdiv_pos
          (div_le_div_of_nonneg_left hx_pos.le (Nat.cast_pos.mpr hpr.pos) hq_le_P))
      exact log_mul_card_le_bt hpr (hq_le_P.trans_lt hP_lt_x) hlog_div hlogx_pos
    have hsub₃ : S₃ ⊆ (primesLE ⌊(P : ℝ)⌋₊).filter (fun q : ℕ ↦ Q₂ < (q : ℝ)) := fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqS, hqQ₂⟩
      rw [Nat.floor_natCast]
      exact mem_filter.mpr ⟨mem_primesLE.mpr
        ⟨(mem_primesLE.mp hqS).1.trans (Nat.sub_le P 1), (mem_primesLE.mp hqS).2⟩, hqQ₂⟩
    have hlogQ₁ : Real.log Q₁ = B * Real.log (Real.log x) := Real.log_rpow hlogx_pos B
    have hlog_ratio : Real.log (P : ℝ) - Real.log Q₂ ≤ 66 + B * Real.log (Real.log x) := by
      rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' hQ₁_pos.ne', Real.log_sqrt hx_pos.le, hlogQ₁]
      have h1 : 2 * Real.log (P : ℝ) - 132 ≤ Real.log x := by
        have := Real.log_le_log (by positivity) hPf_lo
        rw [Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos hP_pos).ne', Real.log_exp,
          Real.log_pow] at this
        push_cast at this; linarith
      linarith
    calc ∑ q ∈ S₃, Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ)
        ≤ ∑ q ∈ S₃, 36 * (x / Real.log x) * (Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
          sum_le_sum hpt
      _ = 36 * (x / Real.log x) * ∑ q ∈ S₃, Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) :=
          (mul_sum ..).symm
      _ ≤ 36 * (x / Real.log x) *
            ∑ q ∈ (primesLE ⌊(P : ℝ)⌋₊).filter (fun q : ℕ ↦ Q₂ < (q : ℝ)),
              Real.log (q : ℝ) / ((q - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub₃ fun q _ _ ↦ by
            have := Real.log_natCast_nonneg q; positivity) (by positivity)
      _ ≤ 36 * (x / Real.log x) * (Real.log (P : ℝ) - Real.log Q₂ + 22) :=
          mul_le_mul_of_nonneg_left
            (sum_primes_Ioc_log_div_pred_le hQ₂_ge2 hP_le.le) (by positivity)
      _ ≤ 36 * (x / Real.log x) * (B * Real.log (Real.log x) + 88) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 / 100 : ℝ) * x := by
          rw [show 36 * (x / Real.log x) * (B * Real.log (Real.log x) + 88) =
            x * (36 * (B * Real.log (Real.log x) + 88) / Real.log x) by ring]
          have hfrac : 36 * (B * Real.log (Real.log x) + 88) / Real.log x ≤ 2 / 100 := by
            rw [div_le_iff₀ hlogx_pos]; linarith
          nlinarith

private theorem exists_sum_small_primes_le :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let P := Nat.nth Nat.Prime k
      let Pf := Nat.nth Nat.Prime (zumkellerEndIndex k)
      ∑ q ∈ primesLE (P - 1),
          Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
        (62 / 100 : ℝ) * (Pf : ℝ) := by
  obtain ⟨B₀, _, C_bv, hC_bv, hbv⟩ :=
    Nat.exists_sum_prime_rpow_window_maxPrimeCountingModError_le 2 (by norm_num)
  obtain ⟨C_pi, hC_pi, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  set B : ℝ := max B₀ 2
  have hB_ge2 : 2 ≤ B := le_max_right _ _
  have hB_ge0 : B₀ ≤ B := le_max_left _ _
  set U₀ : ℝ := max (Real.exp 80) (max (200 * C_pi + 200 * C_bv + 500000) ((100000 * B) ^ 2))
  set K₀ : ℕ := max 2 (Nat.ceil (Real.exp U₀) + 1)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  dsimp only
  set P := Nat.nth Nat.Prime k
  set f := zumkellerEndIndex k
  set Pf := Nat.nth Nat.Prime f
  set x : ℝ := (Pf : ℝ)
  have hP_ge : Real.exp U₀ ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((by omega : Nat.ceil (Real.exp U₀) ≤ k).trans
      (strictMono_nth_prime.id_le k)))
  have hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ) :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans hP_ge
  obtain ⟨hlogP_106, hP_exp100⟩ := log_ge_106_of_exp_ee80 hP_ee
  obtain ⟨hPf_lo, hPf1_hi, _⟩ := exists_nth_prime_zumkellerEndIndex_bounds hP_exp100
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  have hPf_ge_P : (P : ℝ) ≤ x :=
    Nat.cast_le.mpr (strictMono_nth_prime.monotone (le_zumkellerEndIndex k))
  have hx_pos : 0 < x := hP_pos.trans_le hPf_ge_P
  have hlogP_ge_U₀ : U₀ ≤ Real.log (P : ℝ) := by
    rw [← Real.log_exp U₀]; exact Real.log_le_log (Real.exp_pos _) hP_ge
  have hlogx_ge_U₀ : U₀ ≤ Real.log x := hlogP_ge_U₀.trans (Real.log_le_log hP_pos hPf_ge_P)
  have hlogx_ge_C : 200 * C_pi + 200 * C_bv + 500000 ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge_U₀
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hB_ll_le : B * Real.log (Real.log x) ≤ Real.log x / 100000 := by
    have hll_le : Real.log (Real.log x) ≤ √(Real.log x) := by
      have hsq := Real.sqrt_pos.mpr hlogx_pos
      have h1 := Real.log_le_sub_one_of_pos (half_pos hsq)
      rw [Real.log_div hsq.ne' two_ne_zero, Real.log_sqrt hlogx_pos.le] at h1
      linarith [Real.log_two_le_one]
    have hB_le : 100000 * B ≤ √(Real.log x) := by
      rw [Real.le_sqrt (by positivity) hlogx_pos.le]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans hlogx_ge_U₀
    have hsq : √(Real.log x) * √(Real.log x) = Real.log x := Real.mul_self_sqrt hlogx_pos.le
    nlinarith [mul_le_mul hB_le hll_le hll_pos.le (Real.sqrt_nonneg _)]
  have hx_ge_16 : 16 ≤ x := by linarith [Real.add_one_le_exp (100 : ℝ), hP_exp100.trans hPf_ge_P]
  set Q₁ : ℝ := (Real.log x) ^ B
  set Q₂ : ℝ := √x / Q₁
  have hQ₁_ge2 : 2 ≤ Q₁ := by
    have h2 : (2 : ℝ) ^ (2 : ℝ) ≤ (Real.log x) ^ B :=
      (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hB_ge2)
    norm_num at h2; linarith
  have hQ₁_pos : 0 < Q₁ := by linarith
  have hQ₂_pos : 0 < Q₂ := _root_.div_pos (Real.sqrt_pos.mpr hx_pos) hQ₁_pos
  have hQ₁_le_Q₂ : Q₁ ≤ Q₂ := by
    have hle : Real.log Q₁ ≤ Real.log Q₂ := by
      rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' hQ₁_pos.ne', Real.log_sqrt hx_pos.le,
        Real.log_rpow hlogx_pos B]
      linarith
    exact (Real.log_le_log_iff hQ₁_pos hQ₂_pos).mp hle
  have hQ₁_le_sqrt : Q₁ ≤ √x :=
    hQ₁_le_Q₂.trans (_root_.div_le_self (Real.sqrt_nonneg x) (by linarith))
  let S := primesLE (P - 1)
  let S₁ := S.filter (fun q : ℕ ↦ (q : ℝ) ≤ Q₁)
  let S₂ := S.filter (fun q : ℕ ↦ Q₁ < (q : ℝ) ∧ (q : ℝ) ≤ Q₂)
  let S₃ := S.filter (fun q : ℕ ↦ Q₂ < (q : ℝ))
  let F : ℕ → ℝ := fun q ↦
    Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ)
  have hS_split : ∑ q ∈ S, F q = (∑ q ∈ S₁, F q) + (∑ q ∈ S₂, F q) + (∑ q ∈ S₃, F q) := by
    have h12 : Disjoint S₁ S₂ := disjoint_left.mpr fun q h1 h2 ↦ by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; linarith
    have h123 : Disjoint (S₁ ∪ S₂) S₃ := disjoint_left.mpr fun q h1 h2 ↦ by
      have h3 := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h1 | h1
      · linarith [(mem_filter.mp h1).2, hQ₁_le_Q₂]
      · linarith [(mem_filter.mp h1).2.2]
    have hunion : S = (S₁ ∪ S₂) ∪ S₃ := by
      ext q; simp only [S₁, S₂, S₃, mem_union, mem_filter]
      refine ⟨fun hq ↦ ?_, fun h ↦ by rcases h with ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq⟩
      rcases le_or_gt (q : ℝ) Q₁ with h1 | h1
      · exact Or.inl (Or.inl ⟨hq, h1⟩)
      · rcases le_or_gt (q : ℝ) Q₂ with h2 | h2
        · exact Or.inl (Or.inr ⟨hq, h1, h2⟩)
        · exact Or.inr ⟨hq, h2⟩
    rw [hunion, sum_union h123, sum_union h12]
  have hPf_hi : x ≤ Real.exp 133 * (P : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (strictMono_nth_prime.monotone (Nat.le_succ f))).trans hPf1_hi
  have hS₁_le := sum_small_primes_S1_le (P := P) hx_ge_16 (by linarith) hB_ll_le hQ₁_ge2 hQ₁_le_sqrt
  have hS₂_le := sum_small_primes_S2_le (P := P) hB_ge0 hQ₁_ge2 hQ₁_le_Q₂ hlogx_ge_C hC_pi hC_bv
    hx_ge_16 (hpi x (by linarith)) (hbv x (by linarith))
  have hS₃_le := sum_small_primes_S3_le hP_pos hlogP_106 hPf_lo hPf_hi (by linarith) hB_ll_le
    hQ₁_pos (hQ₁_ge2.trans hQ₁_le_Q₂)
  change ∑ q ∈ S, F q ≤ (62 / 100 : ℝ) * x
  linarith

private theorem sum_log_succ_primesInIcc_ge {k : ℕ} {Z₀ : ℝ}
    (hP_ee : Real.exp (Real.exp 80) ≤ (Nat.nth Nat.Prime k : ℝ))
    (hP_Z0 : Z₀ + 1 ≤ (Nat.nth Nat.Prime k : ℝ))
    (hθ : ∀ x : ℝ, Z₀ ≤ x → |Chebyshev.theta x - x| ≤ x / 10) :
    let P := Nat.nth Nat.Prime k
    let Pf := Nat.nth Nat.Prime (zumkellerEndIndex k)
    (88 / 100 : ℝ) * (Pf : ℝ) ≤ ∑ p ∈ primesInIcc P Pf, Real.log ((p + 1 : ℕ) : ℝ) := by
  set P := Nat.nth Nat.Prime k
  set f := zumkellerEndIndex k
  set Pf := Nat.nth Nat.Prime f
  set x : ℝ := (Pf : ℝ)
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  obtain ⟨hlogP_106, hP_100⟩ := log_ge_106_of_exp_ee80 hP_ee
  obtain ⟨hPf_lo, _, _⟩ := exists_nth_prime_zumkellerEndIndex_bounds hP_100
  have hPf_ge_P : (P : ℝ) ≤ x :=
    Nat.cast_le.mpr (strictMono_nth_prime.monotone (le_zumkellerEndIndex k))
  have hge_logp : ∑ p ∈ primesInIcc P Pf, Real.log (p : ℝ) ≤
      ∑ p ∈ primesInIcc P Pf, Real.log ((p + 1 : ℕ) : ℝ) :=
    sum_le_sum fun p hp ↦ Real.log_le_log (Nat.cast_pos.mpr (mem_primesInIcc.mp hp).2.2.pos)
      (by exact_mod_cast Nat.le_succ p)
  have hsplit : ∑ p ∈ primesInIcc P Pf, Real.log (p : ℝ) =
      Chebyshev.theta x - Chebyshev.theta ((P - 1 : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    have hsub : primesLE (P - 1) ⊆ primesLE Pf := fun p hp ↦ by
      rw [mem_primesLE] at hp ⊢
      have hP_le_Pf : P ≤ Pf := strictMono_nth_prime.monotone (le_zumkellerEndIndex k)
      exact ⟨hp.1.trans ((Nat.sub_le P 1).trans hP_le_Pf), hp.2⟩
    have hsdiff : primesLE Pf \ primesLE (P - 1) = primesInIcc P Pf := by
      ext p; simp only [mem_sdiff, mem_primesLE, mem_primesInIcc]
      have hP1 : 1 ≤ P := (Nat.prime_nth_prime k).one_le
      exact ⟨fun ⟨⟨h1, hp⟩, hnot⟩ ↦ ⟨by by_contra hlt; exact hnot ⟨by omega, hp⟩, h1, hp⟩,
        fun ⟨h1, h2, hp⟩ ↦ ⟨⟨h2, hp⟩, fun ⟨h3, _⟩ ↦ by omega⟩⟩
    rw [← hsdiff, sum_sdiff_eq_sub hsub]
  have hP1 : 1 ≤ P := (Nat.prime_nth_prime k).one_le
  have hcast_sub : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub hP1, Nat.cast_one]
  have hθ1 := (abs_le.mp (hθ x (by linarith))).1
  have hθ2 := (abs_le.mp (hθ ((P - 1 : ℕ) : ℝ) (by linarith))).2
  have hP_small : (P : ℝ) ≤ x / 100 := by
    have hP200 : Real.exp 200 ≤ (P : ℝ) := by
      rw [← Real.exp_log hP_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have he68 : (100 : ℝ) ≤ Real.exp 68 := by
      have := Real.pow_div_factorial_le_exp 68 (by norm_num) 2
      norm_num [Nat.factorial] at this; linarith
    have heq : Real.exp (-132) * Real.exp 200 = Real.exp 68 := by rw [← Real.exp_add]; norm_num
    have h1 : (100 : ℝ) ≤ Real.exp (-132) * (P : ℝ) :=
      he68.trans (heq.symm ▸ mul_le_mul_of_nonneg_left hP200 (Real.exp_pos _).le)
    nlinarith
  linarith

private theorem sum_log_succ_split_eq {k : ℕ} (hk : 1 ≤ k) :
    let P := Nat.nth Nat.Prime k
    let Pf := Nat.nth Nat.Prime (zumkellerEndIndex k)
    let Q_set := (primesInIcc P Pf).filter (fun q ↦ ∃ p ∈ primesInIcc P Pf, q ∣ p + 1)
    ∑ p ∈ primesInIcc P Pf, Real.log ((p + 1 : ℕ) : ℝ) =
      (∑ d ∈ (Icc 2 (Pf + 1)).filter (fun d ↦ ¬ d.Prime),
          Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ)) +
      (∑ q ∈ primesLE (P - 1),
          Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ)) +
      (∑ q ∈ Q_set,
          Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ)) := by
  dsimp only
  set P := Nat.nth Nat.Prime k
  set f := zumkellerEndIndex k
  set Pf := Nat.nth Nat.Prime f
  set Q_set := (primesInIcc P Pf).filter (fun q ↦ ∃ p ∈ primesInIcc P Pf, q ∣ p + 1)
  have hPf1_not_prime : ¬ (Pf + 1).Prime := by
    have hPf_gt2 : 2 < Pf :=
      Nat.nth_prime_zero_eq_two ▸ strictMono_nth_prime (by have := le_zumkellerEndIndex k; omega)
    rcases (Nat.prime_nth_prime f).odd_of_ne_two (by omega) with ⟨r, hr⟩
    intro hpr
    rcases (Nat.dvd_prime hpr).mp (⟨r + 1, by omega⟩ : 2 ∣ Pf + 1) with h | h <;> omega
  have hprime_eq : (Icc 2 (Pf + 1)).filter Nat.Prime =
      primesLE (P - 1) ∪ primesInIcc P (Pf + 1) := by
    have hP_le : P ≤ Pf + 1 :=
      (strictMono_nth_prime.monotone (le_zumkellerEndIndex k)).trans (Nat.le_succ Pf)
    ext q; simp only [mem_filter, mem_Icc, mem_union, mem_primesLE, mem_primesInIcc]
    constructor
    · rintro ⟨⟨_, hq2⟩, hpr⟩
      rcases lt_or_ge q P with hlt | hge
      · exact Or.inl ⟨by omega, hpr⟩
      · exact Or.inr ⟨hge, hq2, hpr⟩
    · rintro (⟨hq, hpr⟩ | ⟨_, hq2, hpr⟩)
      · exact ⟨⟨hpr.two_le, by omega⟩, hpr⟩
      · exact ⟨⟨hpr.two_le, hq2⟩, hpr⟩
  have hdisj : Disjoint (primesLE (P - 1)) (primesInIcc P (Pf + 1)) :=
    disjoint_left.mpr fun q h1 h2 ↦ by
      have := (mem_primesLE.mp h1).1; have := (mem_primesInIcc.mp h2).1
      have hP1 : 1 ≤ P := (Nat.prime_nth_prime k).one_le; omega
  have hlarge_eq : ∑ q ∈ primesInIcc P (Pf + 1),
        Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) =
      ∑ q ∈ Q_set,
        Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) := by
    have hsub : Q_set ⊆ primesInIcc P (Pf + 1) := fun q hq ↦ by
      rcases mem_primesInIcc.mp (mem_filter.mp hq).1 with ⟨h1, h2, hpr⟩
      exact mem_primesInIcc.mpr ⟨h1, by omega, hpr⟩
    refine (sum_subset hsub fun q hq hnot ↦ ?_).symm
    rcases mem_primesInIcc.mp hq with ⟨h1, h2, hpr⟩
    have hq_le_Pf : q ≤ Pf := by
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact absurd hpr hPf1_not_prime
      · omega
    have hemp : (primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1) = ∅ :=
      eq_empty_of_forall_notMem fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpI, hdvd⟩
        exact hnot (mem_filter.mpr ⟨mem_primesInIcc.mpr ⟨h1, hq_le_Pf, hpr⟩, p, hpI, hdvd⟩)
    simp [hemp]
  rw [sum_log_succ_eq_sum_vonMangoldt P Pf]
  have hsp1 := (sum_filter_add_sum_filter_not (Icc 2 (Pf + 1)) Nat.Prime
    (fun d ↦ Λ d * (((primesInIcc P Pf).filter (fun p ↦ d ∣ p + 1)).card : ℝ))).symm
  rw [hsp1, add_comm, hprime_eq, sum_union hdisj, ← add_assoc, ← hlarge_eq]
  congr 1
  · congr 1
    exact sum_congr rfl fun q hq ↦ by rw [vonMangoldt_apply_prime (mem_primesLE.mp hq).2]
  · exact sum_congr rfl fun q hq ↦ by rw [vonMangoldt_apply_prime (mem_primesInIcc.mp hq).2.2]

/-- For all sufficiently large `k`, the divisor excess of
`A_k = consecPrimeProd k (zumkellerEndIndex k)` satisfies
`exp (p_k / 10) ≤ (σ 1 A_k - 2 * A_k) / 2`. -/
theorem exists_exp_le_excess_consecPrimeProd_zumkellerEndIndex :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      Real.exp ((Nat.nth Nat.Prime k : ℝ) / 10) ≤
        (((σ 1 (consecPrimeProd k (zumkellerEndIndex k)) -
            2 * consecPrimeProd k (zumkellerEndIndex k)) / 2 : ℕ) : ℝ) := by
  obtain ⟨Z₀, _, hθ⟩ := exists_theta_sub_self_le
  obtain ⟨K₀, hsmall⟩ := exists_sum_small_primes_le
  set k₀ : ℕ := max 2 (max K₀ (max (Nat.ceil (Real.exp (Real.exp 80)) + 1) (Nat.ceil Z₀ + 2)))
  refine ⟨k₀, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hkK₀ : K₀ ≤ k := by omega
  set P := Nat.nth Nat.Prime k
  set f := zumkellerEndIndex k
  set Pf := Nat.nth Nat.Prime f
  set x : ℝ := (Pf : ℝ)
  have hP_ee : Real.exp (Real.exp 80) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((by omega : Nat.ceil (Real.exp (Real.exp 80)) ≤ k).trans
      (strictMono_nth_prime.id_le k)))
  have hP_Z0 : Z₀ + 1 ≤ (P : ℝ) := by
    have h2 : Z₀ + 1 ≤ ((Nat.ceil Z₀ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil Z₀]
    exact h2.trans (Nat.cast_le.mpr ((by omega : Nat.ceil Z₀ + 1 ≤ k).trans
      (strictMono_nth_prime.id_le k)))
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hP_ee
  obtain ⟨hlogP_106, _⟩ := log_ge_106_of_exp_ee80 hP_ee
  have hPf_ge_P : (P : ℝ) ≤ x :=
    Nat.cast_le.mpr (strictMono_nth_prime.monotone (le_zumkellerEndIndex k))
  have hx_pos : 0 < x := hP_pos.trans_le hPf_ge_P
  have hPf_e104 : Real.exp 100000 ≤ x :=
    ((by rw [← Real.exp_log hP_pos]; exact Real.exp_le_exp.mpr (by linarith) :
      Real.exp 100000 ≤ (P : ℝ))).trans hPf_ge_P
  have hsum_succ_ge := sum_log_succ_primesInIcc_ge hP_ee hP_Z0
    (fun y hy ↦ (hθ y hy).trans (by linarith [Real.add_one_le_exp 100000]))
  have hdecomp := sum_log_succ_split_eq hk1
  let Q_set := (primesInIcc P Pf).filter (fun q ↦ ∃ p ∈ primesInIcc P Pf, q ∣ p + 1)
  have hlarge_ge : (21 / 100 : ℝ) * x ≤ ∑ q ∈ Q_set,
      Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) := by
    have hnp := sum_vonMangoldt_not_prime_le (P := P) hPf_e104
    have hsm := hsmall k hkK₀
    linarith
  have hlarge_le : ∑ q ∈ Q_set,
        Real.log (q : ℝ) * (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
      (2 * x / (P : ℝ)) * ∑ q ∈ Q_set, Real.log (q : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun q hq ↦ ?_
    have hq_mem := mem_primesInIcc.mp (mem_filter.mp hq).1
    have hq_ge_P : (P : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq_mem.1
    have hcnt : (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤ 2 * x / (P : ℝ) := by
      have h1 : (((primesInIcc P Pf).filter (fun p ↦ q ∣ p + 1)).card : ℝ) ≤
          (((Pf + 1) / q : ℕ) : ℝ) := by
        exact_mod_cast card_primesInIcc_dvd_succ_le_div (P := P) (Pf := Pf) hq_mem.2.2.one_le
      have h2 : (((Pf + 1) / q : ℕ) : ℝ) ≤ ((Pf + 1 : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
      have h3 : ((Pf + 1 : ℕ) : ℝ) ≤ 2 * x := by
        push_cast; linarith [Real.add_one_le_exp (100000 : ℝ)]
      exact h1.trans (h2.trans ((div_le_div_of_nonneg_right h3 (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hP_pos hq_ge_P)))
    rw [mul_comm (2 * x / (P : ℝ))]
    exact mul_le_mul_of_nonneg_left hcnt (Real.log_natCast_nonneg q)
  have hsum_Q_ge : (P : ℝ) / 10 ≤ ∑ q ∈ Q_set, Real.log (q : ℝ) := by
    have h1 : x * (21 / 100 : ℝ) ≤ x * (2 * (∑ q ∈ Q_set, Real.log (q : ℝ)) / (P : ℝ)) := by
      have h0 := hlarge_ge.trans hlarge_le
      have hdiv : (2 * x / (P : ℝ)) * ∑ q ∈ Q_set, Real.log (q : ℝ) =
          x * (2 * (∑ q ∈ Q_set, Real.log (q : ℝ)) / (P : ℝ)) := by ring
      linarith
    have h2 : (21 / 100 : ℝ) * (P : ℝ) ≤ 2 * ∑ q ∈ Q_set, Real.log (q : ℝ) :=
      (le_div_iff₀ hP_pos).mp (le_of_mul_le_mul_left h1 hx_pos)
    linarith
  have hlogE := sum_log_shiftedPrimeFactors_le_log_excess hk1
  have hE_pos : (0 : ℝ) < (((σ 1 (consecPrimeProd k f) - 2 * consecPrimeProd k f) / 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (excess_pos_consecPrimeProd_zumkellerEndIndex hk1).1
  rw [← Real.exp_log hE_pos]
  exact Real.exp_le_exp.mpr (hsum_Q_ge.trans hlogE)

end AnalyticShiftBounds

end Nat
