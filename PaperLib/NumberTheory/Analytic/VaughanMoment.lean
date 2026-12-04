module

public import PaperLib.NumberTheory.Analytic.VaughanIdentity
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Mean-Square Bounds for Vaughan's Type II Kernel and Related Arithmetic Sums

This module establishes explicit, unconditional estimates for the mean square of Vaughan's
Type II weight $b_V(m) = \sum_{d \mid m,\, d > V} \mu(d)$, together with the elementary
multiplicative harmonic bounds required in its proof and a Chebyshev-strength mean-square bound
for the von Mangoldt function, proved entirely under standard Lean axioms:

- **Totient reciprocal sum (`CircleMethod.sum_Icc_inv_totient_le`)**: for every $X \ge 1$,
  $\sum_{1 \le n \le X} \varphi(n)^{-1} \le 7 (1 + \log X)$.
- **Coprime Möbius harmonic sum (`CircleMethod.abs_sum_Icc_coprime_moebius_div_le`)**: for every
  integer $K \ge 1$ and $X \in \mathbb{N}$,
  $\bigl|\sum_{1 \le v \le X,\, \gcd(v, K) = 1} \mu(v) / v\bigr| \le K / \varphi(K)$.
- **Second moment of Vaughan's Type II weight (`CircleMethod.sum_Icc_vaughanWeightB_sq_le`)**:
  for every $N \ge 1$ and every real cutoff $V \in \mathbb{R}$,
  $\sum_{1 \le m \le N} b_V(m)^2 \le 100\,N\,(1 + \log N)^2$.
- **Chebyshev mean-square von Mangoldt bound (`CircleMethod.sum_Icc_vonMangoldt_sq_le_chebyshev`)**:
  for every $X \ge 1$, $\sum_{1 \le n \le X} \Lambda(n)^2 \le 6 X \log X$.

## Main declarations

- `CircleMethod.sum_Icc_inv_totient_le`: totient reciprocal partial sum bound
  $\sum_{1 \le n \le X} \varphi(n)^{-1} \le 7 (1 + \log X)$.
- `CircleMethod.abs_sum_Icc_coprime_moebius_div_le`: coprime Möbius harmonic bound
  $\bigl|\sum_{1 \le v \le X,\, \gcd(v, K) = 1} \mu(v) / v\bigr| \le K / \varphi(K)$.
- `CircleMethod.sum_Icc_vaughanWeightB_sq_le`: unconditional $O(N (1 + \log N)^2)$ second moment
  for `ArithmeticFunction.vaughanWeightB`.
- `CircleMethod.sum_Icc_vonMangoldt_sq_le_chebyshev`: Chebyshev-based $O(X \log X)$ second moment
  for `ArithmeticFunction.vonMangoldt`.
-/

public section

namespace CircleMethod

private lemma filter_Icc_dvd_eq_image (M d : ℕ) (hd : 1 ≤ d) :
    (Finset.Icc 1 M).filter (fun n ↦ d ∣ n) = (Finset.Icc 1 (M / d)).image (fun k ↦ d * k) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hn1, hnM⟩, ⟨k, rfl⟩⟩
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hn1; omega
    exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd).mpr ((mul_comm k d).trans_le hnM)⟩, rfl⟩
  · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd hk1,
      (mul_comm d k).trans_le ((Nat.le_div_iff_mul_le hd).mp hkM)⟩, dvd_mul_right d k⟩

private lemma abs_moebius_real_le_one (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-! ### 1. Totient reciprocal sum bound -/

private lemma odd_squarefree_le_totient_sq :
    ∀ d : ℕ, 1 ≤ d → Squarefree d → ¬ 2 ∣ d → d ≤ (Nat.totient d) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hsq hnot2
    rcases Nat.eq_or_lt_of_le hn with rfl | hn_gt1
    · simp
    have hn_ne1 : n ≠ 1 := by omega
    set p : ℕ := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn_ne1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp_ne2 : p ≠ 2 := fun hp2 ↦ hnot2 (hp2 ▸ hpn)
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    set m : ℕ := n / p
    have hpm : p * m = n := Nat.mul_div_cancel' hpn
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hpm; omega
    have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
    have hnot_pm : ¬ p ∣ m := fun hdiv ↦
      hp.ne_one (Nat.isUnit_iff.mp (hsq p (hpm ▸ mul_dvd_mul_left p hdiv)))
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_pm
    have hsq_m : Squarefree m := fun x hx ↦ hsq x (hx.trans ⟨p, by rw [← hpm, mul_comm]⟩)
    have hnot2_m : ¬ 2 ∣ m := fun h2m ↦ hnot2 (h2m.trans ⟨p, by rw [← hpm, mul_comm]⟩)
    have ihm : m ≤ (Nat.totient m) ^ 2 := ih m hm_lt hm_pos hsq_m hnot2_m
    have hp_le : p ≤ (p - 1) ^ 2 := by
      have hp1 : 1 ≤ p := hp.one_le
      zify [hp1]
      nlinarith
    have htot : Nat.totient n = (p - 1) * Nat.totient m := by
      rw [← hpm, Nat.totient_mul hcop, Nat.totient_prime hp]
    rw [htot, ← hpm, mul_pow]
    exact Nat.mul_le_mul hp_le ihm

private lemma squarefree_le_two_mul_totient_sq {d : ℕ} (hd : 1 ≤ d) (hsq : Squarefree d) :
    d ≤ 2 * (Nat.totient d) ^ 2 := by
  by_cases h2 : 2 ∣ d
  · set m : ℕ := d / 2
    have h2m : 2 * m = d := Nat.mul_div_cancel' h2
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at h2m; omega
    have hnot2_m : ¬ 2 ∣ m := fun hdiv ↦
      Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsq 2 (h2m ▸ mul_dvd_mul_left 2 hdiv)))
    have hsq_m : Squarefree m := fun x hx ↦ hsq x (hx.trans ⟨2, by rw [← h2m, mul_comm]⟩)
    have ihm : m ≤ (Nat.totient m) ^ 2 := odd_squarefree_le_totient_sq m hm_pos hsq_m hnot2_m
    have htot : Nat.totient d = Nat.totient m := by
      rw [← h2m, Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2_m),
        Nat.totient_two, one_mul]
    rw [htot, ← h2m]
    omega
  · exact (odd_squarefree_le_totient_sq d hd hsq h2).trans (by omega)

private lemma sum_Icc_two_rpow_neg_three_halves_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 2 M, (d : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  by_cases hM : M < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  set K : ℕ := Nat.log 2 M
  let dyad : ℕ → Finset ℕ := fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))
  have hcov : Finset.Icc 2 M ⊆ (Finset.Icc 1 K).biUnion dyad := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.mem_biUnion]
    set k : ℕ := Nat.log 2 d
    refine ⟨k, Finset.mem_Icc.mpr ⟨Nat.log_pos one_lt_two hd.1, Nat.log_mono_right hd.2⟩, ?_⟩
    rw [Finset.mem_Ico]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two d⟩
  have hdisj_dyad : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint dyad := by
    intro k _ j _ hne
    dsimp only [Function.onFun, dyad]
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_Ico] at hd1 hd2
    rcases lt_or_gt_of_ne hne with hkj | hjk
    · have hle : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hle : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hbi : ∑ d ∈ (Finset.Icc 1 K).biUnion dyad, (d : ℝ) ^ (-(3 / 2 : ℝ)) =
      ∑ k ∈ Finset.Icc 1 K, ∑ d ∈ dyad k, (d : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_biUnion hdisj_dyad
  have hblock : ∀ k ∈ Finset.Icc 1 K,
      ∑ d ∈ dyad k, (d : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
    intro k _
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc ∑ d ∈ dyad k, (d : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑ _d ∈ dyad k, ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [Finset.mem_Ico] at hd
          refine Real.rpow_le_rpow_of_nonpos h2k_pos ?_ (by norm_num)
          exact_mod_cast hd.1
      _ = ((2 ^ (k + 1) - 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) := by
          congr 1
          have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.cast_sub hle]
          push_cast
          ring
      _ = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show (k : ℝ) + (k : ℝ) * -(3 / 2 : ℝ) = -(1 / 2 : ℝ) * (k : ℝ) by ring,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hr_nn : 0 ≤ r := by positivity
  have hgeom : ∑ k ∈ Finset.Icc 1 K, r ^ k ≤ 3 := by
    have hshift : ∑ k ∈ Finset.Icc 1 K, r ^ k = r * ∑ j ∈ Finset.range K, r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ']
    have hr_sq : r ^ 2 = 1 / 2 := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have h4r : 4 * r ≤ 3 := by nlinarith
    have hgeom_eq : ∑ j ∈ Finset.range K, r ^ j = (1 - r ^ K) / (1 - r) := by
      rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq]
      congr 1 <;> ring
    rw [hshift, hgeom_eq, mul_div_assoc', div_le_iff₀ (sub_pos.mpr hr_lt)]
    have hpow_nn : 0 ≤ r * r ^ K := mul_nonneg hr_nn (pow_nonneg hr_nn _)
    nlinarith
  calc ∑ d ∈ Finset.Icc 2 M, (d : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ ∑ d ∈ (Finset.Icc 1 K).biUnion dyad, (d : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.Icc 1 K, ∑ d ∈ dyad k, (d : ℝ) ^ (-(3 / 2 : ℝ)) := hbi
    _ ≤ ∑ k ∈ Finset.Icc 1 K, r ^ k := Finset.sum_le_sum hblock
    _ ≤ 3 := hgeom

private lemma sum_Icc_squarefree_inv_mul_totient_le (M : ℕ) :
    ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ ≤ 7 := by
  by_cases hM : M = 0
  · subst hM; simp
  have h1_mem : 1 ∈ (Finset.Icc 1 M).filter Squarefree :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hM⟩, squarefree_one⟩
  rw [← Finset.add_sum_erase _ _ h1_mem]
  have hsub : ((Finset.Icc 1 M).filter Squarefree).erase 1 ⊆ Finset.Icc 2 M := by
    intro d hd
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hd
    exact Finset.mem_Icc.mpr ⟨by omega, hd.2.1.2⟩
  have hpt : ∀ d ∈ ((Finset.Icc 1 M).filter Squarefree).erase 1,
      ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ ≤ 2 * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro d hd
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.2.1.1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hsq : Squarefree d := hd.2.2
    have htot_pos : (0 : ℝ) < Nat.totient d := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    have hineq : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by
      exact_mod_cast squarefree_le_two_mul_totient_sq hd1 hsq
    have hsq_le : (d : ℝ) ≤ (2 * (Nat.totient d : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Nat.totient d : ℝ)]
    have hsqrt_le : (d : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (Nat.totient d : ℝ) := by
      calc (d : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((2 * (Nat.totient d : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hd_pos.le hsq_le (by norm_num)
        _ = 2 * (Nat.totient d : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hmul_le : (d : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * ((d : ℝ) * (Nat.totient d : ℝ)) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd_pos, Real.rpow_one]
      nlinarith
    have hpow_pos : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := by positivity
    rw [Real.rpow_neg hd_pos.le, ← one_div, ← one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) hpow_pos]
    linarith
  have hsum_rest :
      ∑ d ∈ ((Finset.Icc 1 M).filter Squarefree).erase 1,
          ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ ≤ 6 := by
    calc ∑ d ∈ ((Finset.Icc 1 M).filter Squarefree).erase 1,
            ((d : ℝ) * (Nat.totient d : ℝ))⁻¹
        ≤ ∑ d ∈ ((Finset.Icc 1 M).filter Squarefree).erase 1,
            2 * (d : ℝ) ^ (-(3 / 2 : ℝ)) := Finset.sum_le_sum hpt
      _ ≤ ∑ d ∈ Finset.Icc 2 M, 2 * (d : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 2 * ∑ d ∈ Finset.Icc 2 M, (d : ℝ) ^ (-(3 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left (sum_Icc_two_rpow_neg_three_halves_le M) zero_le_two
      _ = 6 := by norm_num
  have h1_val : (((1 : ℕ) : ℝ) * (Nat.totient 1 : ℝ))⁻¹ = 1 := by simp
  linarith

private lemma nat_div_totient_eq_sum_squarefree {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / (Nat.totient n : ℝ)) =
      ∑ d ∈ n.divisors.filter Squarefree, ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
  have hprod : ((n : ℝ) / (Nat.totient n : ℝ)) =
      ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    have hnat : Nat.totient n * ∏ p ∈ n.primeFactors, p =
        n * ∏ p ∈ n.primeFactors, (p - 1) := Nat.totient_mul_prod_primeFactors n
    have hreal : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      have hcast : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
          ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at hcast
      refine hcast.trans ?_
      congr 1
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    have htot_ne : (Nat.totient n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
    have hprod_ne : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      exact sub_ne_zero.mpr hp1.ne'
    have hdiv : (n : ℝ) / (Nat.totient n : ℝ) =
        (∏ p ∈ n.primeFactors, (p : ℝ)) / (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
      rw [div_eq_div_iff htot_ne hprod_ne]
      linarith
    rw [hdiv, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp_sub : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    field_simp
    ring
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_nbij (fun s ↦ ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powerset] at hs
    rw [Finset.mem_filter, Nat.mem_divisors]
    have hdvd_rad : (∏ p ∈ s, p) ∣ (∏ p ∈ n.primeFactors, p) :=
      Finset.prod_dvd_prod_of_subset s n.primeFactors _ hs
    have hsq_s : Squarefree (∏ p ∈ s, p) :=
      fun x hx ↦ Nat.squarefree_prod_primeFactors n x (hx.trans hdvd_rad)
    exact ⟨⟨hdvd_rad.trans (Nat.prod_primeFactors_dvd n), Nat.ne_of_gt hn⟩, hsq_s⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    dsimp only at heq
    have hpf₁ : (∏ p ∈ s₁, p).primeFactors = s₁ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₁ hp)
    have hpf₂ : (∏ p ∈ s₂, p).primeFactors = s₂ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₂ hp)
    rw [← hpf₁, ← hpf₂, heq]
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    refine ⟨d.primeFactors, Finset.mem_coe.mpr (Finset.mem_powerset.mpr
      (Nat.primeFactors_mono hd.1.1 hd.1.2)), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hd.2
  · intro s hs
    rw [Finset.mem_powerset] at hs
    have hpf : (∏ p ∈ s, p).primeFactors = s :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp)
    rw [hpf]

/-- Totient reciprocal sum bound: for every real $X \ge 1$,
$\sum_{1 \le n \le X} \varphi(n)^{-1} \le 7 (1 + \log X)$. -/
theorem sum_Icc_inv_totient_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Nat.totient n : ℝ)⁻¹ ≤ 7 * (1 + Real.log X) := by
  set M : ℕ := ⌊X⌋₊
  have hM : 1 ≤ M := Nat.floor_pos.mpr hX
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hMX : (M : ℝ) ≤ X := Nat.floor_le hX0
  have hrew : ∑ n ∈ Finset.Icc 1 M, (Nat.totient n : ℝ)⁻¹ =
      ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors.filter Squarefree,
        (n : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
    rw [← Finset.mul_sum, ← nat_div_totient_eq_sum_squarefree hn.1]
    field_simp
  have hswap :
      (∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors.filter Squarefree,
          (n : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))) =
        ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
          ((d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))) *
            ∑ k ∈ Finset.Icc 1 (M / d), (k : ℝ)⁻¹ := by
    have hfilter_eq : ∀ n ∈ Finset.Icc 1 M,
        (∑ d ∈ n.divisors.filter Squarefree,
            (n : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))) =
          ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
            if d ∣ n then (n : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) else 0 := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdn, hn0⟩, hsq⟩
        exact ⟨⟨⟨Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, zero_dvd_iff] at hdn; exact hn0 hdn,
          (Nat.le_of_dvd hn.1 hdn).trans hn.2⟩, hsq⟩, hdn⟩
      · rintro ⟨⟨_, hsq⟩, hdn⟩
        exact ⟨⟨hdn, by omega⟩, hsq⟩
    rw [Finset.sum_congr rfl hfilter_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [← Finset.sum_filter]
    rw [filter_Icc_dvd_eq_image M d hd.1.1,
      Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Nat.eq_of_mul_eq_mul_left hd.1.1 heq),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hprod_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d →
      (d : ℝ)⁻¹ * (∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))) =
        ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ := by
    intro d hd hsq
    have htot_eq : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
      have hnat : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
        have hmul := Nat.totient_mul_prod_primeFactors d
        rw [Nat.prod_primeFactors_of_squarefree hsq, mul_comm (Nat.totient d) d] at hmul
        exact Nat.eq_of_mul_eq_mul_left hd hmul
      rw [hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [htot_eq, mul_inv, ← Finset.prod_inv_distrib]
    simp only [one_div]
  have hharm_le : ∀ d : ℕ, 1 ≤ d →
      ∑ k ∈ Finset.Icc 1 (M / d), (k : ℝ)⁻¹ ≤ 1 + Real.log X := by
    intro d _
    have hsub : Finset.Icc 1 (M / d) ⊆ Finset.Icc 1 M :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self M d)
    calc ∑ k ∈ Finset.Icc 1 (M / d), (k : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (harmonic M : ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ 1 + Real.log M := harmonic_le_one_add_log M
      _ ≤ 1 + Real.log X := add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hM) hMX) 1
  rw [hrew, hswap]
  calc ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
          ((d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1))) *
            ∑ k ∈ Finset.Icc 1 (M / d), (k : ℝ)⁻¹
      ≤ ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
          ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ * (1 + Real.log X) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        rw [hprod_tot d hd.1.1 hd.2]
        exact mul_le_mul_of_nonneg_left (hharm_le d hd.1.1) (by positivity)
    _ = (∑ d ∈ (Finset.Icc 1 M).filter Squarefree, ((d : ℝ) * (Nat.totient d : ℝ))⁻¹) *
          (1 + Real.log X) := (Finset.sum_mul _ _ _).symm
    _ ≤ 7 * (1 + Real.log X) :=
        mul_le_mul_of_nonneg_right (sum_Icc_squarefree_inv_mul_totient_le M)
          (add_nonneg zero_le_one (Real.log_nonneg hX))

/-! ### 2. Coprime Möbius harmonic bound -/

private lemma abs_sum_Icc_moebius_div_le (X : ℕ) :
    |∑ v ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius v : ℝ) / v| ≤ 1 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hid : (1 : ℝ) =
      ∑ v ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius v : ℝ) * ((X / v : ℕ) : ℝ) := by
    have hsum1 : ∑ n ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℝ) =
        1 := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
      have h1 : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, hX⟩
      rw [← Finset.add_sum_erase _ _ h1]
      have hrest : ∑ n ∈ (Finset.Icc 1 X).erase 1,
          (((1 : ArithmeticFunction ℤ) n : ℤ) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [Finset.mem_erase] at hn
        simp [hn.1]
      rw [hrest, add_zero]
      simp
    have hswap : ∑ n ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℝ) =
        ∑ v ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius v : ℝ) * ((X / v : ℕ) : ℝ) := by
      have hterm : ∀ n ∈ Finset.Icc 1 X,
          ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℝ) =
            ∑ v ∈ Finset.Icc 1 X,
              if v ∣ n then (ArithmeticFunction.moebius v : ℝ) else 0 := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        rw [ArithmeticFunction.mul_apply, ← Finset.sum_filter, Int.cast_sum]
        refine Finset.sum_nbij (fun x ↦ x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Nat.mem_divisorsAntidiagonal] at hx
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hv1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hx.1.symm ▸ hx.2))
          have hk1 : 1 ≤ x.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hx.1.symm ▸ hx.2))
          exact ⟨⟨hv1, (Nat.le_mul_of_pos_right x.1 hk1).trans (hx.1.le.trans hn.2)⟩,
            ⟨x.2, hx.1.symm⟩⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
          dsimp only at heq
          have hv0 : x₂.1 ≠ 0 := left_ne_zero_of_mul (hx₂.1.symm ▸ hx₂.2)
          ext
          · exact heq
          · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hv0)
              (by simpa [heq] using hx₁.1.trans hx₂.1.symm)
        · intro v hv
          rw [Finset.mem_coe, Finset.mem_filter] at hv
          rcases hv.2 with ⟨k, rfl⟩
          exact ⟨(v, k), Finset.mem_coe.mpr (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by omega⟩), rfl⟩
        · intro x hx
          rw [Nat.mem_divisorsAntidiagonal] at hx
          simp [right_ne_zero_of_mul (hx.1.symm ▸ hx.2)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_Icc] at hv
      rw [← Finset.sum_filter]
      rw [filter_Icc_dvd_eq_image X v hv.1,
        Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Nat.eq_of_mul_eq_mul_left hv.1 heq),
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    exact hsum1.symm.trans hswap
  have hdiv_eq : ∑ v ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius v : ℝ) / v =
      (1 : ℝ) / X +
        ∑ v ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius v : ℝ) *
          (((X % v : ℕ) : ℝ) / (X * v)) := by
    rw [hid, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_Icc] at hv
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv.1
    have hnat : v * (X / v) + X % v = X := Nat.div_add_mod X v
    have hreal : (v : ℝ) * ((X / v : ℕ) : ℝ) + ((X % v : ℕ) : ℝ) = X := by exact_mod_cast hnat
    field_simp
    rw [hreal]
  have herr_le :
      |∑ v ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius v : ℝ) * (((X % v : ℕ) : ℝ) / (X * v))| ≤
        (X - 1 : ℕ) / (X : ℝ) := by
    have h1_mem : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, hX⟩
    calc |∑ v ∈ Finset.Icc 1 X,
            (ArithmeticFunction.moebius v : ℝ) * (((X % v : ℕ) : ℝ) / (X * v))|
        ≤ ∑ v ∈ Finset.Icc 1 X,
            |(ArithmeticFunction.moebius v : ℝ) * (((X % v : ℕ) : ℝ) / (X * v))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ (Finset.Icc 1 X).erase 1,
            |(ArithmeticFunction.moebius v : ℝ)| * (((X % v : ℕ) : ℝ) / (X * v)) := by
          rw [← Finset.add_sum_erase _ _ h1_mem]
          simp only [Nat.mod_one, Nat.cast_zero, zero_div, mul_zero, abs_zero, zero_add]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [abs_mul, abs_of_nonneg
            (div_nonneg (Nat.cast_nonneg (X % v)) (by positivity : (0 : ℝ) ≤ (X : ℝ) * (v : ℝ)))]
      _ ≤ ∑ _v ∈ (Finset.Icc 1 X).erase 1, (1 : ℝ) / X := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [Finset.mem_erase, Finset.mem_Icc] at hv
          have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv.2.1
          have hmod_le : ((X % v : ℕ) : ℝ) ≤ v := by
            exact_mod_cast (Nat.mod_lt X hv.2.1).le
          calc |(ArithmeticFunction.moebius v : ℝ)| * (((X % v : ℕ) : ℝ) / (X * v))
              ≤ 1 * ((v : ℝ) / (X * v)) :=
                mul_le_mul (abs_moebius_real_le_one v)
                  (div_le_div_of_nonneg_right hmod_le (by positivity)) (by positivity) zero_le_one
            _ = 1 / X := by field_simp
      _ = ((X - 1 : ℕ) : ℝ) / X := by
          rw [Finset.sum_const, Finset.card_erase_of_mem h1_mem, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
          ring
  rw [hdiv_eq]
  have htri := (abs_add_le ((1 : ℝ) / X) _).trans (add_le_add le_rfl herr_le)
  rw [abs_of_pos (one_div_pos.mpr hX_pos)] at htri
  have hsum_eq : (1 : ℝ) / X + ((X - 1 : ℕ) : ℝ) / X = 1 := by
    rw [Nat.cast_sub hX, Nat.cast_one]
    field_simp
    ring
  linarith

private lemma coprime_moebius_div_step {K K' p : ℕ} (hp : p.Prime)
    (hcop_pK' : Nat.Coprime p K')
    (hcop_iff : ∀ v : ℕ, Nat.Coprime v K ↔ Nat.Coprime v K' ∧ ¬ p ∣ v) (Y : ℕ) :
    ∑ v ∈ (Finset.Icc 1 Y).filter (fun v ↦ Nat.Coprime v K),
        (ArithmeticFunction.moebius v : ℝ) / v =
      (∑ v ∈ (Finset.Icc 1 Y).filter (fun v ↦ Nat.Coprime v K'),
        (ArithmeticFunction.moebius v : ℝ) / v) +
      (1 / (p : ℝ)) *
        (∑ w ∈ (Finset.Icc 1 (Y / p)).filter (fun w ↦ Nat.Coprime w K),
          (ArithmeticFunction.moebius w : ℝ) / w) := by
  have hpart : (Finset.Icc 1 Y).filter (fun v ↦ Nat.Coprime v K') =
      (Finset.Icc 1 Y).filter (fun v ↦ Nat.Coprime v K) ∪
        ((Finset.Icc 1 (Y / p)).filter (fun w ↦ Nat.Coprime w K')).image (fun w ↦ p * w) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, hcop_iff]
    constructor
    · rintro ⟨⟨hv1, hvY⟩, hvcop⟩
      by_cases hpv : p ∣ v
      · right
        rcases hpv with ⟨w, rfl⟩
        have hw1 : 1 ≤ w := Nat.pos_of_ne_zero fun hw0 ↦ by rw [hw0, mul_zero] at hv1; omega
        have hw_cop : Nat.Coprime w K' := (Nat.coprime_mul_iff_left.mp hvcop).2
        exact ⟨w, ⟨⟨hw1, (Nat.le_div_iff_mul_le hp.pos).mpr ((mul_comm w p).trans_le hvY)⟩,
          hw_cop⟩, rfl⟩
      · exact Or.inl ⟨⟨hv1, hvY⟩, hvcop, hpv⟩
    · rintro (⟨h1, h2, _⟩ | ⟨w, ⟨⟨hw1, hwY⟩, hwcop⟩, rfl⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨⟨Nat.mul_pos hp.pos hw1,
          (mul_comm p w).trans_le ((Nat.le_div_iff_mul_le hp.pos).mp hwY)⟩,
          hcop_pK'.mul_left hwcop⟩
  have hdisj : Disjoint ((Finset.Icc 1 Y).filter (fun v ↦ Nat.Coprime v K))
      (((Finset.Icc 1 (Y / p)).filter (fun w ↦ Nat.Coprime w K')).image (fun w ↦ p * w)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_filter, hcop_iff] at hv1
    rw [Finset.mem_image] at hv2
    rcases hv2 with ⟨w, _, rfl⟩
    exact hv1.2.2 (dvd_mul_right p w)
  have himg :
      (∑ v ∈ ((Finset.Icc 1 (Y / p)).filter (fun w ↦ Nat.Coprime w K')).image (fun w ↦ p * w),
          (ArithmeticFunction.moebius v : ℝ) / v) =
        -(1 / (p : ℝ)) * ∑ w ∈ (Finset.Icc 1 (Y / p)).filter (fun w ↦ Nat.Coprime w K),
          (ArithmeticFunction.moebius w : ℝ) / w := by
    rw [Finset.sum_image (fun w₁ _ w₂ _ heq ↦ Nat.eq_of_mul_eq_mul_left hp.pos heq),
      Finset.mul_sum]
    have hsub_w : (Finset.Icc 1 (Y / p)).filter (fun w ↦ Nat.Coprime w K) ⊆
        (Finset.Icc 1 (Y / p)).filter (fun w ↦ Nat.Coprime w K') := by
      intro w hw
      rw [Finset.mem_filter, hcop_iff] at hw
      exact Finset.mem_filter.mpr ⟨hw.1, hw.2.1⟩
    refine (Finset.sum_subset hsub_w fun w hw1 hw2 ↦ ?_).symm.trans ?_
    · rw [Finset.mem_filter] at hw1 hw2
      have hpw : p ∣ w := by
        by_contra hnot
        exact hw2 ⟨hw1.1, (hcop_iff w).mpr ⟨hw1.2, hnot⟩⟩
      rcases hpw with ⟨t, rfl⟩
      have hnot_sq : ¬ Squarefree (p * (p * t)) := fun hsq ↦
        hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨t, by ring⟩))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
      simp
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Finset.mem_filter, hcop_iff] at hw
      have hcop_pw : Nat.Coprime p w := hp.coprime_iff_not_dvd.mpr hw.2.2
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pw,
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring
  have hunion := congrArg
    (Finset.sum · (fun v : ℕ ↦ (ArithmeticFunction.moebius v : ℝ) / v)) hpart
  rw [Finset.sum_union hdisj, himg] at hunion
  linarith

private lemma abs_sum_Icc_coprime_moebius_div_aux :
    ∀ n : ℕ, ∀ K X : ℕ, K.primeFactors.card ≤ n → 1 ≤ K →
      |∑ v ∈ (Finset.Icc 1 X).filter (fun v ↦ Nat.Coprime v K),
          (ArithmeticFunction.moebius v : ℝ) / v| ≤
        (K : ℝ) / (Nat.totient K : ℝ)
  | 0, K, X, hcard, hK => by
    have hempty : K.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    obtain rfl : K = 1 := (Nat.primeFactors_eq_empty.mp hempty).resolve_left (by omega)
    simpa using abs_sum_Icc_moebius_div_le X
  | n + 1, K, X, hcard, hK => by
    rcases Nat.eq_or_lt_of_le hK with rfl | hK1
    · simpa using abs_sum_Icc_moebius_div_le X
    set p : ℕ := K.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpK : p ∣ K := Nat.minFac_dvd K
    set e : ℕ := K.factorization p
    have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpK
    set K' : ℕ := K / p ^ e
    have hpe_dvd : p ^ e ∣ K := Nat.ordProj_dvd K p
    have hK_eq : p ^ e * K' = K := Nat.mul_div_cancel' hpe_dvd
    have hK'_pos : 1 ≤ K' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hK_eq; omega
    have hnot_pK' : ¬ p ∣ K' := Nat.not_dvd_ordCompl hp (by omega)
    have hcop_pK' : Nat.Coprime p K' := hp.coprime_iff_not_dvd.mpr hnot_pK'
    have hpf_sub : K'.primeFactors ⊆ K.primeFactors.erase p := by
      intro q hq
      have hqp : q ≠ p := fun h ↦ hnot_pK' (h ▸ Nat.dvd_of_mem_primeFactors hq)
      exact Finset.mem_erase.mpr
        ⟨hqp, Nat.primeFactors_mono ⟨p ^ e, by rw [← hK_eq, mul_comm]⟩ (by omega) hq⟩
    have hp_mem : p ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpK, by omega⟩
    have hcard' : K'.primeFactors.card ≤ n := by
      have h1 := Finset.card_le_card hpf_sub
      rw [Finset.card_erase_of_mem hp_mem] at h1
      omega
    have hcop_iff : ∀ v : ℕ, Nat.Coprime v K ↔ Nat.Coprime v K' ∧ ¬ p ∣ v := by
      intro v
      have hvp : Nat.Coprime v p ↔ ¬ p ∣ v := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
      rw [← hK_eq, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff he_pos, hvp, and_comm]
    have htot_eq : (K : ℝ) / (Nat.totient K : ℝ) =
        ((p : ℝ) / ((p : ℝ) - 1)) * ((K' : ℝ) / (Nat.totient K' : ℝ)) := by
      have htot_K : Nat.totient K = p ^ (e - 1) * (p - 1) * Nat.totient K' := by
        rw [← hK_eq, Nat.totient_mul (Nat.Coprime.pow_left e hcop_pK'),
          Nat.totient_prime_pow hp he_pos]
      have hK_cast : (K : ℝ) = (p : ℝ) ^ e * (K' : ℝ) := by exact_mod_cast hK_eq.symm
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp_ne : (p : ℝ) ≠ 0 := by positivity
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
      have htot'_ne : (Nat.totient K' : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hK'_pos).ne'
      rw [htot_K, hK_cast]
      push_cast
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hpow_split : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel he_pos]
      rw [hpow_split]
      have hpow_ne : (p : ℝ) ^ (e - 1) ≠ 0 := by positivity
      field_simp
    have hstrong : ∀ Y : ℕ,
        |∑ v ∈ (Finset.Icc 1 Y).filter (fun v ↦ Nat.Coprime v K),
            (ArithmeticFunction.moebius v : ℝ) / v| ≤
          (K : ℝ) / (Nat.totient K : ℝ) := by
      intro Y
      induction Y using Nat.strong_induction_on with
      | ind Y ihY =>
        rcases Nat.eq_zero_or_pos Y with rfl | hY
        · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.filter_empty,
            Finset.sum_empty, abs_zero]
          positivity
        have h1 := abs_sum_Icc_coprime_moebius_div_aux n K' Y hcard' hK'_pos
        have h2 := ihY (Y / p) (Nat.div_lt_self hY hp.one_lt)
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        have hbound :
            |∑ v ∈ (Finset.Icc 1 Y).filter (fun v ↦ Nat.Coprime v K),
                (ArithmeticFunction.moebius v : ℝ) / v| ≤
              (K' : ℝ) / (Nat.totient K' : ℝ) +
                (1 / (p : ℝ)) * ((K : ℝ) / (Nat.totient K : ℝ)) := by
          rw [coprime_moebius_div_step hp hcop_pK' hcop_iff Y]
          refine (abs_add_le _ _).trans (add_le_add h1 ?_)
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hp_pos)]
          exact mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hp_pos.le)
        refine hbound.trans_eq ?_
        rw [htot_eq]
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
        field_simp [hp_pos.ne', hp1_ne]
        ring
    exact hstrong X

/-- Coprime Möbius harmonic bound: for all integers $K \ge 1$ and $X \in \mathbb{N}$,
$\bigl|\sum_{1 \le v \le X,\, \gcd(v, K) = 1} \mu(v) / v\bigr| \le K / \varphi(K)$. -/
theorem abs_sum_Icc_coprime_moebius_div_le {K : ℕ} (hK : 1 ≤ K) (X : ℕ) :
    |∑ v ∈ (Finset.Icc 1 X).filter (fun v ↦ Nat.Coprime v K),
        (ArithmeticFunction.moebius v : ℝ) / v| ≤
      (K : ℝ) / (Nat.totient K : ℝ) :=
  abs_sum_Icc_coprime_moebius_div_aux K.primeFactors.card K X le_rfl hK

private lemma abs_sum_Ioc_coprime_moebius_div_le {K : ℕ} (hK : 1 ≤ K) (A B : ℕ) :
    |∑ v ∈ (Finset.Ioc A B).filter (fun v ↦ Nat.Coprime v K),
        (ArithmeticFunction.moebius v : ℝ) / v| ≤
      2 * ((K : ℝ) / (Nat.totient K : ℝ)) := by
  by_cases hAB : A ≤ B
  · have hsplit : Finset.Icc 1 B = Finset.Icc 1 (min A B) ∪ Finset.Ioc A B := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (min A B)) (Finset.Ioc A B) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hf : (Finset.Icc 1 B).filter (fun v ↦ Nat.Coprime v K) =
        (Finset.Icc 1 (min A B)).filter (fun v ↦ Nat.Coprime v K) ∪
          (Finset.Ioc A B).filter (fun v ↦ Nat.Coprime v K) := by
      rw [← Finset.filter_union, ← hsplit]
    have hdisj_f : Disjoint ((Finset.Icc 1 (min A B)).filter (fun v ↦ Nat.Coprime v K))
        ((Finset.Ioc A B).filter (fun v ↦ Nat.Coprime v K)) :=
      Finset.disjoint_filter_filter hdisj
    have hsum_B := congrArg
      (Finset.sum · (fun v : ℕ ↦ (ArithmeticFunction.moebius v : ℝ) / v)) hf
    rw [Finset.sum_union hdisj_f] at hsum_B
    have hsub_eq :
        (∑ v ∈ (Finset.Ioc A B).filter (fun v ↦ Nat.Coprime v K),
            (ArithmeticFunction.moebius v : ℝ) / v) =
          (∑ v ∈ (Finset.Icc 1 B).filter (fun v ↦ Nat.Coprime v K),
            (ArithmeticFunction.moebius v : ℝ) / v) -
          (∑ v ∈ (Finset.Icc 1 (min A B)).filter (fun v ↦ Nat.Coprime v K),
            (ArithmeticFunction.moebius v : ℝ) / v) := by
      linarith
    rw [hsub_eq]
    have h1 := abs_sum_Icc_coprime_moebius_div_le hK B
    have h2 := abs_sum_Icc_coprime_moebius_div_le hK (min A B)
    linarith [abs_sub (∑ v ∈ (Finset.Icc 1 B).filter (fun v ↦ Nat.Coprime v K),
        (ArithmeticFunction.moebius v : ℝ) / v)
      (∑ v ∈ (Finset.Icc 1 (min A B)).filter (fun v ↦ Nat.Coprime v K),
        (ArithmeticFunction.moebius v : ℝ) / v)]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, abs_zero]
    positivity

/-! ### 3. Second moment of Vaughan's Type II kernel -/

private lemma moebius_mul_moebius_eq_ite (g u v : ℕ) :
    (ArithmeticFunction.moebius (g * u) : ℝ) * (ArithmeticFunction.moebius (g * v) : ℝ) =
      if Nat.Coprime g u ∧ Nat.Coprime g v then
        (ArithmeticFunction.moebius g : ℝ) ^ 2 *
          (ArithmeticFunction.moebius u : ℝ) * (ArithmeticFunction.moebius v : ℝ)
      else 0 := by
  by_cases h : Nat.Coprime g u ∧ Nat.Coprime g v
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)),
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.1,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.2]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h hp))]
    rw [not_and_or] at h
    have hnot_sq : ∀ x y : ℕ, ¬ Nat.Coprime x y → ¬ Squarefree (x * y) := by
      intro x y hncop hsq
      have hgt : 1 < Nat.gcd x y := by
        rcases eq_or_ne (Nat.gcd x y) 0 with h0 | hne0
        · rw [Nat.gcd_eq_zero_iff] at h0
          rw [h0.1, zero_mul] at hsq
          exact False.elim (not_squarefree_zero hsq)
        · exact lt_of_le_of_ne (Nat.pos_of_ne_zero hne0) (Ne.symm hncop)
      set p : ℕ := (Nat.gcd x y).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpx : p ∣ x := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left x y)
      have hpy : p ∣ y := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right x y)
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (mul_dvd_mul hpx hpy)))
    rcases h with hgu | hgv
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hnot_sq g u hgu)]
      simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hnot_sq g v hgv)]
      simp

private lemma mem_Ioc_floor_div_iff {V : ℝ} {g B v : ℕ} (hg : 1 ≤ g) :
    v ∈ Finset.Ioc ⌊V / (g : ℝ)⌋₊ B ↔ 1 ≤ v ∧ v ≤ B ∧ V < ((g * v : ℕ) : ℝ) := by
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  rw [Finset.mem_Ioc]
  by_cases hV : V < 0
  · have hVg : V / (g : ℝ) < 1 := (div_neg_of_neg_of_pos hV hg_pos).trans zero_lt_one
    rw [Nat.floor_eq_zero.mpr hVg]
    constructor
    · rintro ⟨hv0, hvB⟩
      have hv1 : 1 ≤ v := hv0
      exact ⟨hv1, hvB, hV.trans (by positivity)⟩
    · rintro ⟨hv1, hvB, _⟩
      exact ⟨hv1, hvB⟩
  · have hV0 : 0 ≤ V := not_lt.mp hV
    have hfloor : ⌊V / (g : ℝ)⌋₊ < v ↔ V / (g : ℝ) < (v : ℝ) :=
      Nat.floor_lt (div_nonneg hV0 hg_pos.le)
    have hdiv : V / (g : ℝ) < (v : ℝ) ↔ V < ((g * v : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hg_pos, Nat.cast_mul, mul_comm]
    constructor
    · rintro ⟨hfl, hvB⟩
      exact ⟨by omega, hvB, hdiv.mp (hfloor.mp hfl)⟩
    · rintro ⟨_, hvB, hlt⟩
      exact ⟨hfloor.mpr (hdiv.mpr hlt), hvB⟩

private lemma card_Icc_multiples (M L : ℕ) (hL : 1 ≤ L) :
    ((Finset.Icc 1 M).filter (fun m ↦ L ∣ m)).card = M / L := by
  rw [filter_Icc_dvd_eq_image M L hL,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hL h),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_Icc_vaughanWeightB_sq_eq_lcm_sum (M : ℕ) (V : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vaughanWeightB V m) ^ 2 =
      ∑ p ∈ (((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
          (fun p ↦ V < (p.1 : ℝ) ∧ V < (p.2 : ℝ) ∧ Nat.lcm p.1 p.2 ≤ M)),
        (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ) *
          ((M / Nat.lcm p.1 p.2 : ℕ) : ℝ) := by
  have hexp : ∀ m ∈ Finset.Icc 1 M,
      (ArithmeticFunction.vaughanWeightB V m) ^ 2 =
        ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
          if p.1 ∣ m ∧ p.2 ∣ m ∧ V < (p.1 : ℝ) ∧ V < (p.2 : ℝ) then
            (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ)
          else 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [ArithmeticFunction.vaughanWeightB_apply, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨d₁, d₂⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hd₁m, _⟩, hV₁⟩, ⟨⟨hd₂m, _⟩, hV₂⟩⟩
      have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hd₁m hm.1
      have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_dvd_of_pos hd₂m hm.1
      exact ⟨⟨⟨hd₁_pos, (Nat.le_of_dvd hm.1 hd₁m).trans hm.2⟩,
        ⟨hd₂_pos, (Nat.le_of_dvd hm.1 hd₂m).trans hm.2⟩⟩, hd₁m, hd₂m, hV₁, hV₂⟩
    · rintro ⟨_, hd₁m, hd₂m, hV₁, hV₂⟩
      exact ⟨⟨⟨hd₁m, by omega⟩, hV₁⟩, ⟨⟨hd₂m, by omega⟩, hV₂⟩⟩
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
      (∑ m ∈ Finset.Icc 1 M,
        if p.1 ∣ m ∧ p.2 ∣ m ∧ V < (p.1 : ℝ) ∧ V < (p.2 : ℝ) then
          (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ)
        else 0) =
      if V < (p.1 : ℝ) ∧ V < (p.2 : ℝ) ∧ Nat.lcm p.1 p.2 ≤ M then
        (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ) *
          ((M / Nat.lcm p.1 p.2 : ℕ) : ℝ)
      else 0 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hlcm_pos : 1 ≤ Nat.lcm p.1 p.2 :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    by_cases hV : V < (p.1 : ℝ) ∧ V < (p.2 : ℝ)
    · have hfilt : (Finset.Icc 1 M).filter
          (fun m ↦ p.1 ∣ m ∧ p.2 ∣ m ∧ V < (p.1 : ℝ) ∧ V < (p.2 : ℝ)) =
          (Finset.Icc 1 M).filter (fun m ↦ Nat.lcm p.1 p.2 ∣ m) := by
        ext m
        simp only [Finset.mem_filter, Nat.lcm_dvd_iff, hV.1, hV.2, and_true]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, card_Icc_multiples M _ hlcm_pos,
        nsmul_eq_mul, mul_comm]
      by_cases hle : Nat.lcm p.1 p.2 ≤ M
      · simp [hV.1, hV.2, hle]
      · have hdiv0 : M / Nat.lcm p.1 p.2 = 0 := Nat.div_eq_of_lt (not_le.mp hle)
        simp [hV.1, hV.2, hle, hdiv0]
    · have hzero : ∀ m ∈ Finset.Icc 1 M,
          (if p.1 ∣ m ∧ p.2 ∣ m ∧ V < (p.1 : ℝ) ∧ V < (p.2 : ℝ) then
            (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ)
          else 0) = 0 := by
        intro m _
        rw [ite_eq_right_iff]
        intro hcond
        exact False.elim (hV ⟨hcond.2.2.1, hcond.2.2.2⟩)
      rw [Finset.sum_eq_zero hzero]
      have hnot : ¬ (V < (p.1 : ℝ) ∧ V < (p.2 : ℝ) ∧ Nat.lcm p.1 p.2 ≤ M) :=
        fun hc ↦ hV ⟨hc.1, hc.2.1⟩
      simp [hnot]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]

private lemma sum_lcm_eq_triple_biUnion (M : ℕ) (V : ℝ) :
    ∑ p ∈ (((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
        (fun p ↦ V < (p.1 : ℝ) ∧ V < (p.2 : ℝ) ∧ Nat.lcm p.1 p.2 ≤ M)),
      (ArithmeticFunction.moebius p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ) *
        ((M / Nat.lcm p.1 p.2 : ℕ) : ℝ) =
      ∑ q ∈ ((Finset.Icc 1 M).biUnion fun g ↦
        ((Finset.Icc 1 (M / g)).filter (fun u ↦ V < ((g * u : ℕ) : ℝ))).biUnion fun u ↦
          ((Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter (fun v ↦ Nat.Coprime u v)).image
            fun v ↦ (g, u, v)),
        (ArithmeticFunction.moebius (q.1 * q.2.1) : ℝ) *
          (ArithmeticFunction.moebius (q.1 * q.2.2) : ℝ) *
            ((M / (q.1 * q.2.1 * q.2.2) : ℕ) : ℝ) := by
  refine Finset.sum_nbij'
    (fun p ↦ (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
    (fun q ↦ (q.1 * q.2.1, q.1 * q.2.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hd₁1, hd₁M⟩, ⟨hd₂1, hd₂M⟩⟩, hV₁, hV₂, hlcmM⟩
    set g : ℕ := Nat.gcd d₁ d₂
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ hd₁1
    set u : ℕ := d₁ / g
    set v : ℕ := d₂ / g
    have hgu : g * u = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have hgv : g * v = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgu; omega
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgv; omega
    have hcop_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
    have hlcm_eq : Nat.lcm d₁ d₂ = g * u * v := by
      calc Nat.lcm d₁ d₂ = Nat.lcm (g * u) (g * v) := by rw [hgu, hgv]
        _ = g * Nat.lcm u v := Nat.lcm_mul_left _ _ _
        _ = g * u * v := by rw [hcop_uv.lcm_eq_mul, mul_assoc]
    have hguvM : g * u * v ≤ M := hlcm_eq ▸ hlcmM
    have hgM : g ≤ M := (Nat.le_mul_of_pos_right g hu_pos).trans (hgu.le.trans hd₁M)
    have huM : u ≤ M / g := (Nat.le_div_iff_mul_le hg_pos).mpr
      ((mul_comm u g).trans_le (hgu.le.trans hd₁M))
    have hvM : v ≤ M / (g * u) := (Nat.le_div_iff_mul_le (Nat.mul_pos hg_pos hu_pos)).mpr
      ((mul_comm v (g * u)).trans_le hguvM)
    rw [Finset.mem_biUnion]
    refine ⟨g, Finset.mem_Icc.mpr ⟨hg_pos, hgM⟩, Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, huM⟩, hgu.symm ▸ hV₁⟩,
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
          ⟨(mem_Ioc_floor_div_iff hg_pos).mpr ⟨hv_pos, hvM, hgv.symm ▸ hV₂⟩, hcop_uv⟩, rfl⟩⟩⟩
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨g, hg, hq⟩
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨u, hu, hq⟩
    rw [Finset.mem_image] at hq
    rcases hq with ⟨v, hv, rfl⟩
    rw [Finset.mem_Icc] at hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    rw [Finset.mem_filter, mem_Ioc_floor_div_iff hg.1] at hv
    have hgu_pos : 1 ≤ g * u := Nat.mul_pos hg.1 hu.1.1
    have hguvM : g * u * v ≤ M :=
      (mul_comm (g * u) v ▸ (Nat.le_div_iff_mul_le hgu_pos).mp hv.1.2.1)
    have hguM : g * u ≤ M := (Nat.le_mul_of_pos_right (g * u) hv.1.1).trans hguvM
    have hgvM : g * v ≤ M :=
      ((Nat.le_mul_of_pos_right (g * v) hu.1.1).trans_eq (mul_right_comm g v u)).trans hguvM
    have hlcm_eq : Nat.lcm (g * u) (g * v) = g * u * v := by
      rw [Nat.lcm_mul_left, hv.2.lcm_eq_mul, mul_assoc]
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨hgu_pos, hguM⟩, ⟨Nat.mul_pos hg.1 hv.1.1, hgvM⟩⟩, hu.2, hv.1.2.2,
      hlcm_eq.symm ▸ hguvM⟩
  · rintro ⟨d₁, d₂⟩ _
    simp only [Prod.mk.injEq]
    exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)⟩
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨g, hg, hq⟩
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨u, hu, hq⟩
    rw [Finset.mem_image] at hq
    rcases hq with ⟨v, hv, rfl⟩
    rw [Finset.mem_Icc] at hg
    rw [Finset.mem_filter] at hv
    have hgcd : Nat.gcd (g * u) (g * v) = g := by
      rw [Nat.gcd_mul_left, hv.2.gcd_eq_one, mul_one]
    simp only [hgcd, Nat.mul_div_cancel_left _ hg.1]
  · rintro ⟨d₁, d₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    set g : ℕ := Nat.gcd d₁ d₂
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ hp.1.1.1
    have hgu : g * (d₁ / g) = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have hgv : g * (d₂ / g) = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    have hcop : Nat.Coprime (d₁ / g) (d₂ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hlcm : Nat.lcm d₁ d₂ = d₁ * (d₂ / g) := by
      calc Nat.lcm d₁ d₂ = Nat.lcm (g * (d₁ / g)) (g * (d₂ / g)) := by rw [hgu, hgv]
        _ = g * Nat.lcm (d₁ / g) (d₂ / g) := Nat.lcm_mul_left _ _ _
        _ = g * (d₁ / g) * (d₂ / g) := by rw [hcop.lcm_eq_mul, mul_assoc]
        _ = d₁ * (d₂ / g) := by rw [hgu]
    dsimp only
    rw [hgu, hgv, hlcm]

private lemma sum_Icc_vaughanWeightB_sq_eq_triple_sum (M : ℕ) (V : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vaughanWeightB V m) ^ 2 =
      ∑ g ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius g : ℝ) ^ 2 *
        ∑ u ∈ ((Finset.Icc 1 (M / g)).filter
            (fun u ↦ V < ((g * u : ℕ) : ℝ) ∧ Nat.Coprime g u)),
          (ArithmeticFunction.moebius u : ℝ) *
            ∑ v ∈ ((Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter
                (fun v ↦ Nat.Coprime v (g * u))),
              (ArithmeticFunction.moebius v : ℝ) * ((M / (g * u * v) : ℕ) : ℝ) := by
  rw [sum_Icc_vaughanWeightB_sq_eq_lcm_sum, sum_lcm_eq_triple_biUnion]
  have hdisj_g : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (fun g ↦
      ((Finset.Icc 1 (M / g)).filter (fun u ↦ V < ((g * u : ℕ) : ℝ))).biUnion fun u ↦
        ((Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter (fun v ↦ Nat.Coprime u v)).image
          fun v ↦ (g, u, v)) := by
    intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [Finset.mem_biUnion] at hq₁ hq₂
    rcases hq₁ with ⟨_, _, hq₁⟩
    rcases hq₂ with ⟨_, _, hq₂⟩
    rw [Finset.mem_image] at hq₁ hq₂
    rcases hq₁ with ⟨_, _, rfl⟩
    rcases hq₂ with ⟨_, _, hq₂⟩
    exact hne (congrArg Prod.fst hq₂).symm
  rw [Finset.sum_biUnion hdisj_g]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hdisj_u :
      (((Finset.Icc 1 (M / g)).filter (fun u ↦ V < ((g * u : ℕ) : ℝ))) : Set ℕ).PairwiseDisjoint
        (fun u ↦
          ((Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter (fun v ↦ Nat.Coprime u v)).image
            fun v ↦ (g, u, v)) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [Finset.mem_image] at hq₁ hq₂
    rcases hq₁ with ⟨_, _, rfl⟩
    rcases hq₂ with ⟨_, _, hq₂⟩
    exact hne (congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) hq₂).symm
  rw [Finset.sum_biUnion hdisj_u]
  have hfilt_u : (Finset.Icc 1 (M / g)).filter
        (fun u ↦ V < ((g * u : ℕ) : ℝ) ∧ Nat.Coprime g u) =
      ((Finset.Icc 1 (M / g)).filter (fun u ↦ V < ((g * u : ℕ) : ℝ))).filter
        (fun u ↦ Nat.Coprime g u) := by
    ext u; simp [and_assoc]
  conv_rhs => rw [hfilt_u, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_image (fun v₁ _ v₂ _ heq ↦ congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.2) heq)]
  by_cases hgu : Nat.Coprime g u
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hgu))]
    have hfilt_v : (Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter
          (fun v ↦ Nat.Coprime v (g * u)) =
        ((Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter (fun v ↦ Nat.Coprime u v)).filter
          (fun v ↦ Nat.Coprime g v) := by
      ext v
      simp only [Finset.mem_filter, Nat.coprime_mul_iff_right, Nat.coprime_comm]
      tauto
    conv_rhs => rw [hfilt_v, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [moebius_mul_moebius_eq_ite g u v]
    by_cases hgv : Nat.Coprime g v
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨hgu, hgv⟩)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hgv))]
      ring
    · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hgv hp.2)),
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (hgv hp))]
      ring
  · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hgu hp)), mul_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [moebius_mul_moebius_eq_ite g u v,
      ite_eq_right_iff.mpr (fun hp ↦ False.elim (hgu hp.1)), zero_mul]

private lemma vaughanWeightB_sq_main_le {N : ℝ} (hN : 1 ≤ N) (V : ℝ) :
    |(⌊N⌋₊ : ℝ) * ∑ g ∈ Finset.Icc 1 ⌊N⌋₊, ((ArithmeticFunction.moebius g : ℝ) ^ 2 / g) *
        ∑ u ∈ ((Finset.Icc 1 (⌊N⌋₊ / g)).filter
            (fun u ↦ V < ((g * u : ℕ) : ℝ) ∧ Nat.Coprime g u)),
          ((ArithmeticFunction.moebius u : ℝ) / u) *
            ∑ v ∈ ((Finset.Ioc ⌊V / (g : ℝ)⌋₊ (⌊N⌋₊ / (g * u))).filter
                (fun v ↦ Nat.Coprime v (g * u))),
              (ArithmeticFunction.moebius v : ℝ) / v| ≤
      98 * (⌊N⌋₊ : ℝ) * (1 + Real.log N) ^ 2 := by
  set M : ℕ := ⌊N⌋₊
  let Uset : ℕ → Finset ℕ := fun g ↦
    (Finset.Icc 1 (M / g)).filter (fun u ↦ V < ((g * u : ℕ) : ℝ) ∧ Nat.Coprime g u)
  let Vset : ℕ → ℕ → Finset ℕ := fun g u ↦
    (Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter (fun v ↦ Nat.Coprime v (g * u))
  have hL_nn : 0 ≤ 1 + Real.log N := add_nonneg zero_le_one (Real.log_nonneg hN)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
  have hsum_bound :
      |∑ g ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius g : ℝ) ^ 2 / g) *
          ∑ u ∈ Uset g, ((ArithmeticFunction.moebius u : ℝ) / u) *
            ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v| ≤
        2 * (∑ n ∈ Finset.Icc 1 M, (Nat.totient n : ℝ)⁻¹) ^ 2 := by
    calc |∑ g ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius g : ℝ) ^ 2 / g) *
            ∑ u ∈ Uset g, ((ArithmeticFunction.moebius u : ℝ) / u) *
              ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v|
        ≤ ∑ g ∈ Finset.Icc 1 M, |((ArithmeticFunction.moebius g : ℝ) ^ 2 / g) *
            ∑ u ∈ Uset g, ((ArithmeticFunction.moebius u : ℝ) / u) *
              ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ Finset.Icc 1 M,
            2 * (Nat.totient g : ℝ)⁻¹ * ∑ u ∈ Finset.Icc 1 M, (Nat.totient u : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          rw [Finset.mem_Icc] at hg
          have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg.1
          have hmoeb_g : |(ArithmeticFunction.moebius g : ℝ) ^ 2 / g| ≤ (g : ℝ)⁻¹ := by
            rw [abs_div, abs_pow, abs_of_pos hg_pos, div_eq_mul_inv]
            have hm := abs_moebius_real_le_one g
            have hsq : |(ArithmeticFunction.moebius g : ℝ)| ^ 2 ≤ 1 := by
              nlinarith [abs_nonneg (ArithmeticFunction.moebius g : ℝ)]
            exact (mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hg_pos.le)).trans_eq (one_mul _)
          rw [abs_mul]
          have hu_bound :
              |∑ u ∈ Uset g, ((ArithmeticFunction.moebius u : ℝ) / u) *
                  ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v| ≤
                ∑ u ∈ Uset g, 2 * ((g : ℝ) / (Nat.totient g : ℝ)) * (Nat.totient u : ℝ)⁻¹ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
            rw [Finset.mem_filter, Finset.mem_Icc] at hu
            have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu.1.1
            have hgu_pos : 1 ≤ g * u := Nat.mul_pos hg.1 hu.1.1
            have hmoeb_u : |(ArithmeticFunction.moebius u : ℝ) / u| ≤ (u : ℝ)⁻¹ := by
              rw [abs_div, abs_of_pos hu_pos, div_eq_mul_inv]
              exact (mul_le_mul_of_nonneg_right (abs_moebius_real_le_one u)
                (inv_nonneg.mpr hu_pos.le)).trans_eq (one_mul _)
            have hv_bound := abs_sum_Ioc_coprime_moebius_div_le hgu_pos
              ⌊V / (g : ℝ)⌋₊ (M / (g * u))
            have htot_gu : ((g * u : ℕ) : ℝ) / (Nat.totient (g * u) : ℝ) =
                ((g : ℝ) / (Nat.totient g : ℝ)) * ((u : ℝ) / (Nat.totient u : ℝ)) := by
              rw [Nat.totient_mul hu.2.2]
              push_cast
              ring
            rw [abs_mul]
            calc |(ArithmeticFunction.moebius u : ℝ) / u| *
                    |∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v|
                ≤ (u : ℝ)⁻¹ * (2 * (((g * u : ℕ) : ℝ) / (Nat.totient (g * u) : ℝ))) :=
                  mul_le_mul hmoeb_u hv_bound (abs_nonneg _) (inv_nonneg.mpr hu_pos.le)
              _ = 2 * ((g : ℝ) / (Nat.totient g : ℝ)) * (Nat.totient u : ℝ)⁻¹ := by
                  rw [htot_gu]
                  field_simp
          have hUsub : Uset g ⊆ Finset.Icc 1 M := fun u hu ↦ by
            rw [Finset.mem_filter, Finset.mem_Icc] at hu
            exact Finset.mem_Icc.mpr ⟨hu.1.1, hu.1.2.trans (Nat.div_le_self M g)⟩
          calc |(ArithmeticFunction.moebius g : ℝ) ^ 2 / g| *
                  |∑ u ∈ Uset g, ((ArithmeticFunction.moebius u : ℝ) / u) *
                    ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v|
              ≤ (g : ℝ)⁻¹ * ∑ u ∈ Uset g,
                  2 * ((g : ℝ) / (Nat.totient g : ℝ)) * (Nat.totient u : ℝ)⁻¹ :=
                mul_le_mul hmoeb_g hu_bound (abs_nonneg _) (inv_nonneg.mpr hg_pos.le)
            _ = 2 * (Nat.totient g : ℝ)⁻¹ * ∑ u ∈ Uset g, (Nat.totient u : ℝ)⁻¹ := by
                rw [← Finset.mul_sum]
                have hg_ne : (g : ℝ) ≠ 0 := hg_pos.ne'
                field_simp
            _ ≤ 2 * (Nat.totient g : ℝ)⁻¹ * ∑ u ∈ Finset.Icc 1 M, (Nat.totient u : ℝ)⁻¹ := by
                refine mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ ↦ by positivity)
                  (by positivity)
      _ = 2 * (∑ n ∈ Finset.Icc 1 M, (Nat.totient n : ℝ)⁻¹) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, sq]
          ring
  have htot := sum_Icc_inv_totient_le hN
  have htot_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, (Nat.totient n : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq : (∑ n ∈ Finset.Icc 1 M, (Nat.totient n : ℝ)⁻¹) ^ 2 ≤
      (7 * (1 + Real.log N)) ^ 2 := by nlinarith
  calc (M : ℝ) * |∑ g ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius g : ℝ) ^ 2 / g) *
          ∑ u ∈ Uset g, ((ArithmeticFunction.moebius u : ℝ) / u) *
            ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v|
      ≤ (M : ℝ) * (2 * (∑ n ∈ Finset.Icc 1 M, (Nat.totient n : ℝ)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_bound (Nat.cast_nonneg M)
    _ ≤ (M : ℝ) * (2 * (7 * (1 + Real.log N)) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
    _ = 98 * (M : ℝ) * (1 + Real.log N) ^ 2 := by ring

private lemma vaughanWeightB_sq_err_le {N : ℝ} (hN : 1 ≤ N) (V : ℝ) :
    |∑ g ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.moebius g : ℝ) ^ 2 *
        ∑ u ∈ ((Finset.Icc 1 (⌊N⌋₊ / g)).filter
            (fun u ↦ V < ((g * u : ℕ) : ℝ) ∧ Nat.Coprime g u)),
          (ArithmeticFunction.moebius u : ℝ) *
            ∑ v ∈ ((Finset.Ioc ⌊V / (g : ℝ)⌋₊ (⌊N⌋₊ / (g * u))).filter
                (fun v ↦ Nat.Coprime v (g * u))),
              (ArithmeticFunction.moebius v : ℝ) *
                (((⌊N⌋₊ % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))| ≤
      (⌊N⌋₊ : ℝ) * (1 + Real.log N) ^ 2 := by
  set M : ℕ := ⌊N⌋₊
  let Uset : ℕ → Finset ℕ := fun g ↦
    (Finset.Icc 1 (M / g)).filter (fun u ↦ V < ((g * u : ℕ) : ℝ) ∧ Nat.Coprime g u)
  let Vset : ℕ → ℕ → Finset ℕ := fun g u ↦
    (Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter (fun v ↦ Nat.Coprime v (g * u))
  have hL_nn : 0 ≤ 1 + Real.log N := add_nonneg zero_le_one (Real.log_nonneg hN)
  have hstep_abs :
      |∑ g ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius g : ℝ) ^ 2 *
          ∑ u ∈ Uset g, (ArithmeticFunction.moebius u : ℝ) *
            ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
              (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))| ≤
        ∑ g ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc 1 M, (M : ℝ) / ((g : ℝ) * (u : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg ↦ ?_)
    rw [Finset.mem_Icc] at hg
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg.1
    have hmoeb_g : |(ArithmeticFunction.moebius g : ℝ) ^ 2| ≤ 1 := by
      rw [abs_pow]
      have hm := abs_moebius_real_le_one g
      nlinarith [abs_nonneg (ArithmeticFunction.moebius g : ℝ)]
    have hUsub : Uset g ⊆ Finset.Icc 1 M := fun u hu ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hu
      exact Finset.mem_Icc.mpr ⟨hu.1.1, hu.1.2.trans (Nat.div_le_self M g)⟩
    rw [abs_mul]
    calc |(ArithmeticFunction.moebius g : ℝ) ^ 2| *
            |∑ u ∈ Uset g, (ArithmeticFunction.moebius u : ℝ) *
              ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
                (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))|
        ≤ 1 * ∑ u ∈ Uset g,
            |(ArithmeticFunction.moebius u : ℝ) *
              ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
                (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))| :=
          mul_le_mul hmoeb_g (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ = ∑ u ∈ Uset g, |(ArithmeticFunction.moebius u : ℝ)| *
            |∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
              (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))| := by
          rw [one_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ u ∈ Uset g, (M : ℝ) / ((g : ℝ) * (u : ℝ)) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hu
          have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu.1.1
          have hVsub : Vset g u ⊆ Finset.Icc 1 (M / (g * u)) := fun v hv ↦ by
            rw [Finset.mem_filter, mem_Ioc_floor_div_iff hg.1] at hv
            exact Finset.mem_Icc.mpr ⟨hv.1.1, hv.1.2.1⟩
          have hv_sum :
              |∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
                  (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))| ≤
                (M : ℝ) / ((g : ℝ) * (u : ℝ)) := by
            calc |∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
                    (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))|
                ≤ ∑ v ∈ Vset g u, |(ArithmeticFunction.moebius v : ℝ) *
                    (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _v ∈ Vset g u, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun v hv ↦ ?_
                  rw [Finset.mem_filter, mem_Ioc_floor_div_iff hg.1] at hv
                  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv.1.1
                  have hguv_pos : 1 ≤ g * u * v := Nat.mul_pos (Nat.mul_pos hg.1 hu.1.1) hv.1.1
                  have hmod : ((M % (g * u * v) : ℕ) : ℝ) ≤ (g : ℝ) * (u : ℝ) * (v : ℝ) := by
                    exact_mod_cast (Nat.mod_lt M hguv_pos).le
                  have hfrac_nn :
                      0 ≤ ((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)) :=
                    div_nonneg (Nat.cast_nonneg _) (by positivity)
                  have hfrac_le :
                      ((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)) ≤ 1 :=
                    (div_le_one (by positivity)).mpr hmod
                  have hm := abs_moebius_real_le_one v
                  rw [abs_mul, abs_of_nonneg hfrac_nn]
                  nlinarith [abs_nonneg (ArithmeticFunction.moebius v : ℝ)]
              _ ≤ ∑ _v ∈ Finset.Icc 1 (M / (g * u)), (1 : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hVsub fun _ _ _ ↦ zero_le_one
              _ = ((M / (g * u) : ℕ) : ℝ) := by
                  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
              _ ≤ (M : ℝ) / ((g : ℝ) * (u : ℝ)) := by
                  rw [le_div_iff₀ (by positivity)]
                  exact_mod_cast Nat.div_mul_le_self M (g * u)
          calc |(ArithmeticFunction.moebius u : ℝ)| *
                  |∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
                    (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))|
              ≤ 1 * ((M : ℝ) / ((g : ℝ) * (u : ℝ))) :=
                mul_le_mul (abs_moebius_real_le_one u) hv_sum (abs_nonneg _) zero_le_one
            _ = (M : ℝ) / ((g : ℝ) * (u : ℝ)) := one_mul _
      _ ≤ ∑ u ∈ Finset.Icc 1 M, (M : ℝ) / ((g : ℝ) * (u : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ ↦ by positivity
  have hharm : ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
    calc ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹
        = (harmonic M : ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ 1 + Real.log N := harmonic_floor_le_one_add_log N hN
  have hharm_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hfact :
      ∑ g ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc 1 M, (M : ℝ) / ((g : ℝ) * (u : ℝ)) =
        (M : ℝ) * (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  calc |∑ g ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius g : ℝ) ^ 2 *
          ∑ u ∈ Uset g, (ArithmeticFunction.moebius u : ℝ) *
            ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
              (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))|
      ≤ (M : ℝ) * (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ^ 2 := hstep_abs.trans_eq hfact
    _ ≤ (M : ℝ) * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg M)

/-- Unconditional $O(N (1 + \log N)^2)$ mean-square bound for Vaughan's Type II kernel:
for every real $N \ge 1$ and every real cutoff $V \in \mathbb{R}$,
$\sum_{1 \le m \le N} b_V(m)^2 \le 100\,N\,(1 + \log N)^2$. -/
theorem sum_Icc_vaughanWeightB_sq_le {N : ℝ} (hN : 1 ≤ N) (V : ℝ) :
    ∑ m ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2 ≤
      100 * N * (1 + Real.log N) ^ 2 := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  set M : ℕ := ⌊N⌋₊
  have hMN : (M : ℝ) ≤ N := Nat.floor_le hN0
  let Uset : ℕ → Finset ℕ := fun g ↦
    (Finset.Icc 1 (M / g)).filter (fun u ↦ V < ((g * u : ℕ) : ℝ) ∧ Nat.Coprime g u)
  let Vset : ℕ → ℕ → Finset ℕ := fun g u ↦
    (Finset.Ioc ⌊V / (g : ℝ)⌋₊ (M / (g * u))).filter (fun v ↦ Nat.Coprime v (g * u))
  let Smain : ℝ :=
    (M : ℝ) * ∑ g ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius g : ℝ) ^ 2 / g) *
      ∑ u ∈ Uset g, ((ArithmeticFunction.moebius u : ℝ) / u) *
        ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v
  let Serr : ℝ :=
    ∑ g ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius g : ℝ) ^ 2 *
      ∑ u ∈ Uset g, (ArithmeticFunction.moebius u : ℝ) *
        ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) *
          (((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)))
  have hsplit : ∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vaughanWeightB V m) ^ 2 =
      Smain - Serr := by
    rw [sum_Icc_vaughanWeightB_sq_eq_triple_sum M V]
    dsimp only [Smain, Serr]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.mem_Icc] at hg
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg.1
    have hg_main :
        (M : ℝ) * (((ArithmeticFunction.moebius g : ℝ) ^ 2 / g) *
            ∑ u ∈ Uset g, ((ArithmeticFunction.moebius u : ℝ) / u) *
              ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v) =
          (ArithmeticFunction.moebius g : ℝ) ^ 2 *
            ∑ u ∈ Uset g, (ArithmeticFunction.moebius u : ℝ) *
              (((M : ℝ) / ((g : ℝ) * (u : ℝ))) *
                ∑ v ∈ Vset g u, (ArithmeticFunction.moebius v : ℝ) / v) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hg_main, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu.1.1
    rw [← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_filter, mem_Ioc_floor_div_iff hg.1] at hv
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv.1.1
    have hnat : g * u * v * (M / (g * u * v)) + M % (g * u * v) = M := Nat.div_add_mod M _
    have hreal : (g : ℝ) * (u : ℝ) * (v : ℝ) * ((M / (g * u * v) : ℕ) : ℝ) +
        ((M % (g * u * v) : ℕ) : ℝ) = M := by exact_mod_cast hnat
    have hquot : ((M / (g * u * v) : ℕ) : ℝ) =
        (M : ℝ) / ((g : ℝ) * (u : ℝ)) * (1 / (v : ℝ)) -
          ((M % (g * u * v) : ℕ) : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)) := by
      field_simp
      linarith
    rw [hquot]
    ring
  have hmain_le : |Smain| ≤ 98 * (M : ℝ) * (1 + Real.log N) ^ 2 :=
    vaughanWeightB_sq_main_le hN V
  have herr_le : |Serr| ≤ (M : ℝ) * (1 + Real.log N) ^ 2 :=
    vaughanWeightB_sq_err_le hN V
  have hle_sum : ∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.vaughanWeightB V m) ^ 2 ≤
      |Smain| + |Serr| := by
    rw [hsplit]
    linarith [le_abs_self Smain, neg_le_abs Serr]
  have h99 : 99 * (M : ℝ) * (1 + Real.log N) ^ 2 ≤ 100 * N * (1 + Real.log N) ^ 2 := by
    have hsq_nn : 0 ≤ (1 + Real.log N) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-! ### 4. Chebyshev-strength mean-square bound for the von Mangoldt function -/

/-- Chebyshev mean-square bound for the von Mangoldt function: for every real $X \ge 1$,
$\sum_{1 \le n \le X} \Lambda(n)^2 \le 6 X \log X$. -/
theorem sum_Icc_vonMangoldt_sq_le_chebyshev {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2 ≤ 6 * X * Real.log X := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hstep1 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2 ≤
      Real.log X * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
    have hn_le : (n : ℝ) ≤ X :=
      (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hX0)
    have hlam_le : ArithmeticFunction.vonMangoldt n ≤ Real.log X :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn_pos hn_le)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hlam_le ArithmeticFunction.vonMangoldt_nonneg
  have hpsi_eq : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n = Chebyshev.psi X := by
    rw [Chebyshev.psi_eq_sum_Icc]
    have hIcc : Finset.Icc 0 ⌊X⌋₊ = insert 0 (Finset.Icc 1 ⌊X⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have hpsi_le : Chebyshev.psi X ≤ (Real.log 4 + 4) * X := Chebyshev.psi_le_const_mul_self hX0
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlog4_lt : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith
  calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2
      ≤ Real.log X * Chebyshev.psi X := hpsi_eq ▸ hstep1
    _ ≤ Real.log X * ((Real.log 4 + 4) * X) :=
        mul_le_mul_of_nonneg_left hpsi_le hlogX_nn
    _ ≤ Real.log X * (6 * X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hX0) hlogX_nn
    _ = 6 * X * Real.log X := by ring

/-! ### 5. Concrete non-vacuity witness -/

/-- Concrete non-vacuity witness for `CircleMethod.sum_Icc_vaughanWeightB_sq_le`: at $N = 4$ and
$V = 1$, the second moment $\sum_{1 \le m \le 4} b_1(m)^2$ is strictly positive and satisfies the
upper bound $100 N (1 + \log N)^2$. -/
theorem exists_vaughanWeightB_sq_witness :
    ∃ N V : ℝ, 1 ≤ N ∧
      0 < ∑ m ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2 ∧
      ∑ m ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2 ≤
        100 * N * (1 + Real.log N) ^ 2 := by
  refine ⟨4, 1, by norm_num, ?_, sum_Icc_vaughanWeightB_sq_le (by norm_num) 1⟩
  have h2_mem : 2 ∈ Finset.Icc 1 ⌊(4 : ℝ)⌋₊ := by
    rw [show ⌊(4 : ℝ)⌋₊ = 4 by norm_num, Finset.mem_Icc]
    omega
  have hb2 : ArithmeticFunction.vaughanWeightB (1 : ℝ) 2 = -1 := by
    rw [ArithmeticFunction.vaughanWeightB_apply]
    have hfilt : (Nat.divisors 2).filter (fun d : ℕ ↦ (1 : ℝ) < d) = {2} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd2, _⟩, h1d⟩
        have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
        have hgt : 1 < d := by exact_mod_cast h1d
        omega
      · rintro rfl
        exact ⟨⟨dvd_rfl, by norm_num⟩, by norm_num⟩
    rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  have hterm_le : (ArithmeticFunction.vaughanWeightB (1 : ℝ) 2) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 ⌊(4 : ℝ)⌋₊, (ArithmeticFunction.vaughanWeightB (1 : ℝ) m) ^ 2 :=
    Finset.single_le_sum (fun m _ ↦ sq_nonneg _) h2_mem
  rw [hb2] at hterm_le
  linarith

end CircleMethod
