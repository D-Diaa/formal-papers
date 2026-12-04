module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.CRTCount

import Mathlib.Analysis.PSeries
import PaperLib.NumberTheory.Sieve.FundamentalLemma

/-!
# Fundamental Lemma Sieve Bound for Coprime GCD Divisor Sums

This module establishes the weighted coprime GCD divisor-sum bound
`exists_sifted_coprime_gcd_sum_le` using the Fundamental Lemma of sieve theory
(`Finset.exists_abs_siftedSum_Icc_sub_le_rpow`) and Rankin's trick.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with coprime divisor-sum sieve bounds.

## Main results

- `GCDGraphCore.exists_sifted_coprime_gcd_sum_le`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
- A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*,
  Mathematika 37 (1990), no. 2, 190–200, DOI: `10.1112/S0025579300013012`.
-/

public section

open Filter
open scoped BigOperators

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

private lemma totient_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hs : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j))) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hs (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [Nat.totient_mul hcop, ih (hs.mono (Finset.subset_insert a s))]

private lemma nat_prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hs : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j)))
    (hd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hs (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (hs.mono (Finset.subset_insert a s)) fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))

private lemma squarefree_finset_prod_primes {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    Squarefree (∏ p ∈ F, p) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert p F hp ih =>
    rw [Finset.prod_insert hp]
    have hp_pr := hF p (Finset.mem_insert_self p F)
    have hF' : ∀ q ∈ F, q.Prime := fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ F, q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp_pr (hF' q hq)).mpr (fun h ↦ hp (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, ih hF'⟩

private lemma prod_one_sub_inv_le_of_sieve {K : ℝ}
    (hdim : ∀ P : ℕ, Nat.IsOneSidedSieveDimension P (fun d ↦ (1 : ℝ) / (d : ℝ)) 1 K)
    (P : ℕ) {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤ K * (Real.log z / Real.log w) := by
  have h := (Nat.isOneSidedSieveDimension_iff.mp (hdim P)).2.2.2.2 hw hwz
  simpa only [Real.rpow_one] using h

private lemma prod_le_prod_of_subset_of_one_le_real {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (hf_nn : ∀ i ∈ s, 0 ≤ f i) (hf_one : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have h1 : ∀ u : Finset ℕ, (∀ i ∈ u, 1 ≤ f i) → 1 ≤ ∏ i ∈ u, f i := by
    intro u hu
    induction u using Finset.induction with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hu a (Finset.mem_insert_self a u))
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left (Finset.prod_nonneg hf_nn)
    (h1 (t \ s) fun i hi ↦ hf_one i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)

private lemma sqrt_finset_prod_nat (d : Finset ℕ) :
    Real.sqrt ((∏ p ∈ d, p : ℕ) : ℝ) = ∏ p ∈ d, Real.sqrt (p : ℝ) := by
  induction d using Finset.induction with
  | empty => simp
  | @insert p d hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg p), ih]

private lemma prime_dvd_finset_prod_mem {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hdvd : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Nat.dvd_one] at hdvd; exact absurd hdvd hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hqs, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩

private lemma prod_one_add_sqrt_totient_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 + (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))) ≤
      Real.exp (2 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
  have hsumb : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hprod :
      (∏ p ∈ S, (1 + (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))) ≤
        Real.exp (∑ p ∈ S, (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Real.exp_sum]
    have hind : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        (∏ p ∈ T, (1 + (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))) ≤
          ∏ p ∈ T, Real.exp ((1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
      intro T hT
      induction T using Finset.induction with
      | empty => simp
      | @insert p T hp ih =>
        have hT' : ∀ q ∈ T, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        exact mul_le_mul
          (by linarith [Real.add_one_le_exp ((1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))])
          (ih hT') (Finset.prod_nonneg fun q hq ↦ by
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hT' q hq).two_le
            have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
            positivity) (by positivity)
    exact hind S hS
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hterm : ∑ p ∈ S, (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ p ∈ S, 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
    have hpm1_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hpow_eq : (p : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (p : ℝ) * (p : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hp0,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hden : (p : ℝ) ^ (3 / 2 : ℝ) / 2 ≤ Real.sqrt (p : ℝ) * ((p : ℝ) - 1) := by
      rw [hpow_eq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hpm1_ge hsqrt_pos.le
    calc (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
        ≤ 1 / ((p : ℝ) ^ (3 / 2 : ℝ) / 2) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring
  calc ∑ p ∈ S, (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ S, 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := hterm
    _ = 2 * ∑ p ∈ S, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ 2 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (hsumb.sum_le_tsum S (fun n _ ↦ by positivity)) (by norm_num)

private lemma sieve_main_card_le {K C_FL : ℝ} (hK1 : 1 ≤ K) (hC_FL_pos : 0 < C_FL)
    (hdim : ∀ P : ℕ, Nat.IsOneSidedSieveDimension P (fun d ↦ (1 : ℝ) / (d : ℝ)) 1 K)
    (hFL : ∀ (P : ℕ), Squarefree P → ∀ (a g : ℕ → ℝ) (N : ℕ),
      (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) → ∀ (X z : ℝ), 0 ≤ X → 2 ≤ z →
        P.IsOneSidedSieveDimension g 1 K → (∀ p ∈ P.primeFactors, ↑p ≤ z) → ∀ (u : ℝ), 1 ≤ u →
          |((Finset.Icc 1 N).siftedSum a fun x ↦ x.gcd P) - X * ∏ p ∈ P.primeFactors, (1 - g p)| ≤
            C_FL * u ^ (-u / 2) * X * ∏ p ∈ P.primeFactors, (1 - g p) +
              ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z ^ u),
                |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ d ∣ n), a n - g d * X|)
    {dstar N P D₁ : ℕ} (hNR : (2 : ℝ) ^ 42 ≤ (N : ℝ))
    (hP_sqf : Squarefree P) (hP_pos : 0 < P) (hP_dvd_dstar : P ∣ dstar)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ))
    (hP_prod_pos : 0 < ∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))
    (hP_inv_le : (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
      (K / Real.log 2) * (N : ℝ) ^ (1 / 20 : ℝ))
    (hz2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ))
    (hD₁_pos : 0 < D₁) (hD₁_sq : (D₁ : ℝ) ^ 2 ≤ (N : ℝ)) :
    (((Finset.Icc 1 (N / D₁)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) ≤
      (1 + C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) + K / Real.log 2) * ((N : ℝ) / (D₁ : ℝ)) *
        ∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  let N₁ := N / D₁
  let z : ℝ := (N : ℝ) ^ (1 / 20 : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 42 := by positivity
    linarith
  have hD₁_le_sqrt : (D₁ : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg D₁) hN_pos.le]
    exact hD₁_sq
  have hN_div_ge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / (D₁ : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hD₁_posR : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
    rw [le_div_iff₀ hD₁_posR]
    calc Real.sqrt (N : ℝ) * (D₁ : ℝ)
        ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left hD₁_le_sqrt hsqrt_pos.le
      _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
  have hN₁_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N₁ : ℝ) := by
    have hN₁_ge : (N : ℝ) / (D₁ : ℝ) - 1 ≤ (N₁ : ℝ) := by
      have hD₁_posR : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hD₁_posR]
      have hlt : N < (N / D₁ + 1) * D₁ := by
        have := Nat.lt_div_mul_add hD₁_pos (a := N)
        linarith
      exact_mod_cast hlt.le
    have hsqrt_ge : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hNR' : (2 : ℝ) ^ (42 : ℝ) ≤ (N : ℝ) := by
        simpa [Real.rpow_natCast] using hNR
      calc (2 : ℝ) ≤ (2 : ℝ) ^ (21 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ (42 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hNR' (by norm_num)
    linarith
  have hcard_le_sift :
      ((Finset.Icc 1 N₁).filter (fun k ↦ Nat.Coprime k dstar)).card ≤
        ((Finset.Icc 1 N₁).filter (fun k ↦ Nat.gcd k P = 1)).card := by
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.coprime_dvd_right hP_dvd_dstar⟩
  have hsift_le :
      (((Finset.Icc 1 N₁).filter (fun k ↦ Nat.gcd k P = 1)).card : ℝ) =
        (Finset.Icc 1 N₁).siftedSum (fun _ ↦ 1) (Nat.gcd · P) := by
    rw [Finset.siftedSum_one]
  have hfl_N₁ := hFL P hP_sqf (fun _ ↦ (1 : ℝ)) (fun r ↦ (1 : ℝ) / (r : ℝ)) N₁
    (fun _ _ ↦ zero_le_one) (N₁ : ℝ) z (Nat.cast_nonneg N₁) hz2 (hdim P) hpz 3
    (by norm_num : (1 : ℝ) ≤ 3)
  have hrem_le :
      (∑ r ∈ P.divisors.filter (fun r : ℕ ↦ (r : ℝ) ≤ z ^ (3 : ℝ)),
        |(∑ k ∈ Finset.Icc 1 N₁ with r ∣ k, (1 : ℝ)) -
          ((1 : ℝ) / (r : ℝ)) * (N₁ : ℝ)|) ≤ z ^ (3 : ℝ) := by
    have hterm_r : ∀ r ∈ P.divisors.filter (fun r : ℕ ↦ (r : ℝ) ≤ z ^ (3 : ℝ)),
        |(∑ k ∈ Finset.Icc 1 N₁ with r ∣ k, (1 : ℝ)) -
          ((1 : ℝ) / (r : ℝ)) * (N₁ : ℝ)| ≤ 1 := fun r hr ↦ by
      have hr_dvd : r ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
      have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hP_pos
      have hsum_eq :
          (∑ k ∈ Finset.Icc 1 N₁ with r ∣ k, (1 : ℝ)) = ((N₁ / r : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have hbij : ((Finset.Icc 1 N₁).filter (fun k ↦ r ∣ k)) =
            (Finset.Icc 1 (N₁ / r)).image (fun m ↦ r * m) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨h1k, hkN⟩, m, rfl⟩
            have hm1 : 1 ≤ m := by
              by_contra h0
              have : m = 0 := by omega
              subst this; simp at h1k
            exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le hr_pos).mpr (by rw [mul_comm]; exact hkN)⟩, rfl⟩
          · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
            exact ⟨⟨Nat.mul_pos hr_pos hm1,
              by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr_pos).mp hmN⟩, ⟨m, rfl⟩⟩
        rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hr_pos.ne')]
        simp
      rw [hsum_eq, abs_le]
      have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have hdiv_le : ((N₁ / r : ℕ) : ℝ) ≤ (1 : ℝ) / (r : ℝ) * (N₁ : ℝ) := by
        rw [one_div_mul_eq_div]
        exact Nat.cast_div_le
      have hdiv_gt : (1 : ℝ) / (r : ℝ) * (N₁ : ℝ) < ((N₁ / r : ℕ) : ℝ) + 1 := by
        rw [one_div_mul_eq_div, div_lt_iff₀ hrR]
        have hlt := Nat.lt_div_mul_add hr_pos (a := N₁)
        exact_mod_cast (by linarith : N₁ < (N₁ / r + 1) * r)
      exact ⟨by linarith, by linarith⟩
    calc _ ≤ ∑ _r ∈ P.divisors.filter (fun r : ℕ ↦ (r : ℝ) ≤ z ^ (3 : ℝ)), (1 : ℝ) :=
            Finset.sum_le_sum hterm_r
      _ ≤ ∑ _r ∈ Finset.Icc 1 ⌊z ^ (3 : ℝ)⌋₊, (1 : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ zero_le_one)
            intro r hr
            obtain ⟨hr_d, hrz⟩ := Finset.mem_filter.mp hr
            have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr_d) hP_pos
            exact Finset.mem_Icc.mpr ⟨hr_pos, Nat.le_floor hrz⟩
      _ ≤ z ^ (3 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
            have : ⌊z ^ (3 : ℝ)⌋₊ + 1 - 1 = ⌊z ^ (3 : ℝ)⌋₊ := by omega
            rw [this]
            exact Nat.floor_le (by positivity)
  have hz3_le : z ^ (3 : ℝ) ≤ (K / Real.log 2) * (N₁ : ℝ) *
      ∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hz3_eq : z ^ (3 : ℝ) = (N : ℝ) ^ (3 / 20 : ℝ) := by
      simp only [z, ← Real.rpow_mul hN_pos.le]
      congr 1; norm_num
    have hN_pow_cmp : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h2_le_N3 : (2 : ℝ) ≤ (N : ℝ) ^ (3 / 10 : ℝ) := by
        have hNR' : (2 : ℝ) ^ (42 : ℝ) ≤ (N : ℝ) := by
          simpa [Real.rpow_natCast] using hNR
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (12.6 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (42 : ℝ)) ^ (3 / 10 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ (3 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hNR' (by norm_num)
      have hsplit_pow : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [hsplit_pow]
      nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 5 : ℝ)]
    have hN_pow_20 : (N : ℝ) ^ (3 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc z ^ (3 : ℝ) = (N : ℝ) ^ (3 / 20 : ℝ) := hz3_eq
      _ = ((N : ℝ) ^ (3 / 20 : ℝ) *
            (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹)) *
            (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by
          rw [mul_assoc, Finset.prod_inv_distrib, inv_mul_cancel₀ hP_prod_pos.ne', mul_one]
      _ ≤ ((N : ℝ) ^ (3 / 20 : ℝ) * ((K / Real.log 2) * (N : ℝ) ^ (1 / 20 : ℝ))) *
            (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by
          gcongr
      _ = (K / Real.log 2) * ((N : ℝ) ^ (3 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) *
            (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by ring
      _ = (K / Real.log 2) * (N : ℝ) ^ (1 / 5 : ℝ) *
            (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by rw [hN_pow_20]
      _ ≤ (K / Real.log 2) * (N₁ : ℝ) *
            (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by
          gcongr
          exact hN_pow_cmp.trans hN₁_ge_half
  have hN₁_le_div : (N₁ : ℝ) ≤ (N : ℝ) / (D₁ : ℝ) := Nat.cast_div_le
  have hfl_upper := (abs_le.mp hfl_N₁).2
  calc (((Finset.Icc 1 N₁).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ)
      ≤ (Finset.Icc 1 N₁).siftedSum (fun _ ↦ 1) (Nat.gcd · P) := by
        rw [← hsift_le]; exact_mod_cast hcard_le_sift
    _ ≤ (N₁ : ℝ) * (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) +
          C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) * (N₁ : ℝ) *
            (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) +
          (∑ r ∈ P.divisors.filter (fun r : ℕ ↦ (r : ℝ) ≤ z ^ (3 : ℝ)),
            |(∑ k ∈ Finset.Icc 1 N₁ with r ∣ k, (1 : ℝ)) -
              ((1 : ℝ) / (r : ℝ)) * (N₁ : ℝ)|) := by
        linarith
    _ ≤ (N₁ : ℝ) * (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) +
          C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) * (N₁ : ℝ) *
            (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) +
          (K / Real.log 2) * (N₁ : ℝ) * (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) :=
        by linarith [hrem_le.trans hz3_le]
    _ = (1 + C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) + K / Real.log 2) * (N₁ : ℝ) *
          (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by ring
    _ ≤ (1 + C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) + K / Real.log 2) *
          ((N : ℝ) / (D₁ : ℝ)) *
          (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by gcongr


/-- Uniform Fundamental Lemma and Rankin bound for the coprime GCD divisor sum. -/
theorem exists_sifted_coprime_gcd_sum_le :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ (g dstar N : ℕ), 1 ≤ g → 1 ≤ dstar → 1 ≤ N →
        ∀ D : ℝ, (N : ℝ) ≤ 2 * D → 2 * D < (N : ℝ) + 1 →
          (∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m dstar),
            ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
              (p : ℝ) / ((p : ℝ) - 1)) ≤
            C_S * (N : ℝ) *
              ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                (1 - (1 : ℝ) / (p : ℝ)) := by
  classical
  obtain ⟨K, hK1, hdim⟩ := isOneSidedSieveDimension_one_div
  obtain ⟨C_FL, hC_FL_pos, hFL⟩ :=
    Finset.exists_abs_siftedSum_Icc_sub_le_rpow (κ := 1) (K := K) zero_lt_one hK1
  let C_rankin : ℝ := Real.exp (2 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)
  let C_small : ℝ := 42 * K * Real.exp 1
  let C_large_tail : ℝ := (8 * K / Real.log 2) * C_rankin
  let C_large_main : ℝ :=
    40 * K * Real.exp 1 * (1 + C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) + K / Real.log 2)
  let C_S : ℝ := max C_small (C_large_main + C_large_tail)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_S_pos : 0 < C_S := by
    have : 0 < C_small := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C_S, hC_S_pos, fun g dstar N hg hdstar hN D hND_lo hND_hi ↦ ?_⟩
  have hprod_pos_le :
      0 < ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
        (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
      by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
    linarith
  rcases lt_or_ge N (2 ^ 42) with hN_small | hN_large
  · have hD_lt : D < (2 : ℝ) ^ 42 := by
      have : (N : ℝ) + 1 ≤ (2 : ℝ) ^ 42 := by exact_mod_cast hN_small
      linarith
    have hinv_le :
        (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
          (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤ 42 * K := by
      have hsub : dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D) ⊆
          dstar.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (2 : ℝ) ^ 42) := by
        intro p hp
        obtain ⟨hp_d, hpD⟩ := Finset.mem_filter.mp hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors hp_d).two_le
        exact Finset.mem_filter.mpr ⟨hp_d, hp2, hpD.trans_lt hD_lt⟩
      have hprod_sub :
          (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
            (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
          ∏ p ∈ dstar.primeFactors.filter
              (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (2 : ℝ) ^ 42),
            (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
        refine prod_le_prod_of_subset_of_one_le_real hsub (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
            by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
          have : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
          positivity
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
            by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
            linarith
          have hle1 : 1 - (1 : ℝ) / (p : ℝ) ≤ 1 := by
            have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
            linarith
          exact (one_le_inv₀ hpos).mpr hle1
      have hs := prod_one_sub_inv_le_of_sieve hdim dstar (by norm_num : (2 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 42)
      have hlog42 : Real.log ((2 : ℝ) ^ 42) / Real.log 2 = 42 := by
        rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog2_pos.ne']
      rw [hlog42] at hs
      exact hprod_sub.trans (hs.trans_eq (mul_comm K 42))
    have hsum_le :
        (∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m dstar),
          ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
            (p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp 1 * (N : ℝ) := by
      calc _ ≤ ∑ m ∈ Finset.Icc 1 N,
              ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                (p : ℝ) / ((p : ℝ) - 1) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun m _ _ ↦ Finset.prod_nonneg fun p hp ↦ ?_
            have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
              by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
        _ ≤ ∑ m ∈ Finset.Icc 1 N,
              ∏ p ∈ (Nat.gcd m g).primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
            refine Finset.sum_le_sum fun m _ ↦
              prod_le_prod_of_subset_of_one_le_real Finset.sdiff_subset (fun p hp ↦ ?_)
                (fun p hp _ ↦ ?_)
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
                by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
              have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              positivity
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
                by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              exact (one_le_div hp1).mpr (by linarith)
        _ ≤ Real.exp 1 * (N : ℝ) := sum_Icc_prod_one_sub_inv_le g N hg
    calc _ ≤ Real.exp 1 * (N : ℝ) := hsum_le
      _ = (Real.exp 1 * (N : ℝ)) *
            ((∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
             (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)))) := by
          rw [Finset.prod_inv_distrib, inv_mul_cancel₀ hprod_pos_le.ne', mul_one]
      _ ≤ (Real.exp 1 * (N : ℝ)) * (42 * K *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))) := by
          gcongr
      _ = C_small * (N : ℝ) *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)) := by simp only [C_small]; ring
      _ ≤ C_S * (N : ℝ) *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)) := by
          gcongr; exact le_max_left _ _
  · let S := g.primeFactors \ dstar.primeFactors
    have hS : ∀ p ∈ S, p.Prime :=
      fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hprod_eq : ∀ m ∈ (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m dstar),
        (∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) =
          ∑ d ∈ S.powerset,
            if (∏ p ∈ d, p) ∣ m then
              (1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ)
            else 0 := fun m _ ↦ by
      let S_m := (Nat.gcd m g).primeFactors \ dstar.primeFactors
      have hSm_sub : S_m ⊆ S := by
        intro p hp
        obtain ⟨hpg, hpd⟩ := Finset.mem_sdiff.mp hp
        have hp_pr := Nat.prime_of_mem_primeFactors hpg
        have hp_dvd : p ∣ g := (Nat.dvd_of_mem_primeFactors hpg).trans (Nat.gcd_dvd_right m g)
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩, hpd⟩
      have hterm : ∀ p ∈ S_m,
          (p : ℝ) / ((p : ℝ) - 1) = 1 + (1 : ℝ) / ((p : ℝ) - 1) := fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_one_add]
      have hpow_sub : S_m.powerset ⊆ S.powerset := Finset.powerset_mono.mpr hSm_sub
      have hzero :
          ∑ d ∈ S.powerset \ S_m.powerset,
            (if (∏ p ∈ d, p) ∣ m then (1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hd
        have hndvd : ¬ (∏ p ∈ d, p) ∣ m := by
          intro hdm
          apply hd.2
          intro p hp
          have hpS := hd.1 hp
          have hp_pr := hS p hpS
          have hpm : p ∣ m := (Finset.dvd_prod_of_mem _ hp).trans hdm
          have hpg : p ∣ g := Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hpS).1
          exact Finset.mem_sdiff.mpr
            ⟨Nat.mem_primeFactors.mpr
              ⟨hp_pr, Nat.dvd_gcd hpm hpg, Nat.gcd_ne_zero_right (by omega)⟩,
              (Finset.mem_sdiff.mp hpS).2⟩
        simp [hndvd]
      have hSm_eq :
          ∑ d ∈ S_m.powerset,
            (if (∏ p ∈ d, p) ∣ m then (1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ) else 0) =
            ∑ d ∈ S_m.powerset, ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_sub : d ⊆ S_m := Finset.mem_powerset.mp hd
        have hd_primes : ∀ p ∈ d, p.Prime := fun p hp ↦ hS p (hSm_sub (hd_sub hp))
        have hd_dvd : (∏ p ∈ d, p) ∣ m := by
          refine nat_prod_dvd_of_pairwise_coprime d id ?_ fun p hp ↦ ?_
          · intro p₁ hp₁ p₂ hp₂ hne
            exact (Nat.coprime_primes (hd_primes p₁ hp₁) (hd_primes p₂ hp₂)).mpr hne
          · exact (Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp (hd_sub hp)).1).trans
              (Nat.gcd_dvd_left m g)
        simp only [eq_true hd_dvd, ite_true]
        have htot : (∏ p ∈ d, p).totient = ∏ p ∈ d, (p - 1) := by
          have hcop_pair : (d : Set ℕ).Pairwise (fun p₁ p₂ ↦ Nat.Coprime p₁ p₂) :=
            fun p₁ hp₁ p₂ hp₂ hne ↦
              (Nat.coprime_primes (hd_primes p₁ hp₁) (hd_primes p₂ hp₂)).mpr hne
          have h := totient_finset_prod_of_pairwise_coprime d (fun p ↦ p) hcop_pair
          rw [h]
          exact Finset.prod_congr rfl fun p hp ↦ Nat.totient_prime (hd_primes p hp)
        rw [htot]
        push_cast
        rw [one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp1 : 1 ≤ p := (hd_primes p hp).one_lt.le
        rw [one_div, Nat.cast_sub hp1, Nat.cast_one]
      rw [← Finset.sum_sdiff hpow_sub, hzero, zero_add, hSm_eq]
    rw [Finset.sum_congr rfl hprod_eq, Finset.sum_comm]
    have hd_card : ∀ d ∈ S.powerset,
        (∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m dstar),
          if (∏ p ∈ d, p) ∣ m then (1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ) else 0) =
          (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) *
            ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ)) := fun d hd ↦ by
      let D₁ := ∏ p ∈ d, p
      have hd_sub : d ⊆ S := Finset.mem_powerset.mp hd
      have hD₁_pos : 0 < D₁ := Finset.prod_pos fun p hp ↦ (hS p (hd_sub hp)).pos
      have hD₁_cop : Nat.Coprime D₁ dstar := by
        refine Nat.Coprime.prod_left fun p hp ↦ ?_
        have hpS := hd_sub hp
        have hp_pr := hS p hpS
        have hnd := (Finset.mem_sdiff.mp hpS).2
        refine hp_pr.coprime_iff_not_dvd.mpr fun hdv ↦ hnd ?_
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hdv, by omega⟩
      have hbij :
          ((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m dstar)).filter (fun m ↦ D₁ ∣ m) =
            ((Finset.Icc 1 (N / D₁)).filter (fun k ↦ Nat.Coprime k dstar)).image
              (fun k ↦ D₁ * k) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨h1m, hmN⟩, hm_cop⟩, k, rfl⟩
          have hk1 : 1 ≤ k := by
            by_contra h0
            have : k = 0 := by omega
            subst this; simp at h1m
          have hkN : k ≤ N / D₁ := (Nat.le_div_iff_mul_le hD₁_pos).mpr (by rw [mul_comm]; exact hmN)
          have hk_cop : Nat.Coprime k dstar := hm_cop.coprime_dvd_left (dvd_mul_left k D₁)
          exact ⟨k, ⟨⟨hk1, hkN⟩, hk_cop⟩, rfl⟩
        · rintro ⟨k, ⟨⟨hk1, hkN⟩, hk_cop⟩, rfl⟩
          have hm1 : 1 ≤ D₁ * k := Nat.mul_pos hD₁_pos hk1
          have hmN : D₁ * k ≤ N := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hD₁_pos).mp hkN
          exact ⟨⟨⟨hm1, hmN⟩, hD₁_cop.mul_left hk_cop⟩, ⟨k, rfl⟩⟩
      have hcard_eq :
          (((Finset.Icc 1 (N / D₁)).filter (fun k ↦ Nat.Coprime k dstar)).image
              (fun k ↦ D₁ * k)).card =
            ((Finset.Icc 1 (N / D₁)).filter (fun k ↦ Nat.Coprime k dstar)).card :=
        Finset.card_image_of_injective _ (mul_right_injective₀ hD₁_pos.ne')
      rw [← Finset.sum_filter, hbij, Finset.sum_const, nsmul_eq_mul, hcard_eq]
    rw [Finset.sum_congr rfl hd_card]
    let T_le := S.powerset.filter (fun d ↦ (∏ p ∈ d, p) ^ 2 ≤ N)
    let T_gt := S.powerset.filter (fun d ↦ N < (∏ p ∈ d, p) ^ 2)
    have hsplit_T :
        (∑ d ∈ S.powerset,
          (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) *
            ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ))) =
          (∑ d ∈ T_le,
            (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) *
              ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ))) +
          (∑ d ∈ T_gt,
            (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) *
              ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ))) := by
      have hnot : S.powerset.filter (fun d ↦ ¬ (∏ p ∈ d, p) ^ 2 ≤ N) = T_gt := by
        ext d; simp [T_gt]
      rw [← hnot]
      exact (Finset.sum_filter_add_sum_filter_not S.powerset
        (fun d ↦ (∏ p ∈ d, p) ^ 2 ≤ N) _).symm
    rw [hsplit_T]
    have hNR : (2 : ℝ) ^ 42 ≤ (N : ℝ) := by exact_mod_cast hN_large
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    -- Tail `T_gt`: Rankin's trick
    have htail_le :
        (∑ d ∈ T_gt,
          (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) *
            ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ))) ≤
          C_large_tail * (N : ℝ) *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)) := by
      have hinv_D_le :
          (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
            (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
            (8 * K / Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hsub : dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D) ⊆
            dstar.primeFactors.filter
              (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (N : ℝ)) := by
          intro p hp
          obtain ⟨hp_d, hpD⟩ := Finset.mem_filter.mp hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
            by exact_mod_cast (Nat.prime_of_mem_primeFactors hp_d).two_le
          exact Finset.mem_filter.mpr ⟨hp_d, hp2, by linarith⟩
        have hprod_sub :
            (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
            ∏ p ∈ dstar.primeFactors.filter
                (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (N : ℝ)),
              (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          refine prod_le_prod_of_subset_of_one_le_real hsub (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
              by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
            have : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
            positivity
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
              by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
              have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
              linarith
            have hle1 : 1 - (1 : ℝ) / (p : ℝ) ≤ 1 := by
              have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
              linarith
            exact (one_le_inv₀ hpos).mpr hle1
        have hs := prod_one_sub_inv_le_of_sieve hdim dstar (by norm_num : (2 : ℝ) ≤ 2)
          (by linarith : (2 : ℝ) ≤ 2 * (N : ℝ))
        have hlog2N : Real.log (2 * (N : ℝ)) ≤ 8 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          have h2N_le : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          have hlog_sq : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
            have h1 := Real.log_le_log (by positivity) h2N_le
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          have hlog_rpow : Real.log (N : ℝ) = 4 * Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Real.log_rpow hN_pos]; ring
          have hx_ge : Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ))
            linarith
          linarith
        calc _ ≤ K * (Real.log (2 * (N : ℝ)) / Real.log 2) := hprod_sub.trans hs
          _ ≤ K * (8 * (N : ℝ) ^ (1 / 4 : ℝ) / Real.log 2) := by
              gcongr
          _ = (8 * K / Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
      have hsum_gt :
          (∑ d ∈ T_gt,
            (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) *
              ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ))) ≤
            (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) * C_rankin := by
        calc _ ≤ ∑ d ∈ T_gt,
                ((N : ℝ) / ((∏ p ∈ d, p : ℕ) : ℝ)) *
                  ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ)) := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              have hcard :
                  (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter
                      (fun k ↦ Nat.Coprime k dstar)).card : ℝ) ≤
                    (N : ℝ) / ((∏ p ∈ d, p : ℕ) : ℝ) := by
                have h1 : ((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter
                    (fun k ↦ Nat.Coprime k dstar)).card ≤ N / ∏ p ∈ d, p := by
                  calc _ ≤ (Finset.Icc 1 (N / ∏ p ∈ d, p)).card := Finset.card_filter_le _ _
                    _ = N / ∏ p ∈ d, p := by simp
                exact (by exact_mod_cast h1 : _ ≤ ((N / ∏ p ∈ d, p : ℕ) : ℝ)).trans Nat.cast_div_le
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ ∑ d ∈ T_gt, (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
                ∏ p ∈ d, (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) := by
              refine Finset.sum_le_sum fun d hd ↦ ?_
              have hd_mem := Finset.mem_filter.mp hd
              have hd_sub := Finset.mem_powerset.mp hd_mem.1
              have hd_primes : ∀ p ∈ d, p.Prime := fun p hp ↦ hS p (hd_sub hp)
              let D₁ := ∏ p ∈ d, p
              have hN_lt_D1 : (N : ℝ) < (D₁ : ℝ) ^ 2 := by exact_mod_cast hd_mem.2
              have hN4_le : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (D₁ : ℝ) := by
                have h1 : Real.sqrt (N : ℝ) ≤ (D₁ : ℝ) := by
                  rw [Real.sqrt_le_left (Nat.cast_nonneg D₁)]
                  exact hN_lt_D1.le
                have h2 : Real.sqrt (Real.sqrt (N : ℝ)) ≤ Real.sqrt (D₁ : ℝ) :=
                  Real.sqrt_le_sqrt h1
                rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hN_pos.le, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h2
              have hD1_pos : (0 : ℝ) < (D₁ : ℝ) :=
                by exact_mod_cast Finset.prod_pos fun p hp ↦ (hd_primes p hp).pos
              have hsqrt_D1 : Real.sqrt (D₁ : ℝ) = ∏ p ∈ d, Real.sqrt (p : ℝ) :=
                sqrt_finset_prod_nat d
              have htot_D1 : (D₁.totient : ℝ) = ∏ p ∈ d, ((p : ℝ) - 1) := by
                have hcop_pair : (d : Set ℕ).Pairwise (fun p₁ p₂ ↦ Nat.Coprime p₁ p₂) :=
                  fun p₁ hp₁ p₂ hp₂ hne ↦
                    (Nat.coprime_primes (hd_primes p₁ hp₁) (hd_primes p₂ hp₂)).mpr hne
                have h := totient_finset_prod_of_pairwise_coprime d (fun p ↦ p) hcop_pair
                dsimp only [D₁]
                rw [h]
                push_cast
                refine Finset.prod_congr rfl fun p hp ↦ ?_
                have hp1 : 1 ≤ p := (hd_primes p hp).one_lt.le
                rw [Nat.totient_prime (hd_primes p hp), Nat.cast_sub hp1, Nat.cast_one]
              have hprod_eq_rhs :
                  (N : ℝ) ^ (-(1 / 4 : ℝ)) *
                    ∏ p ∈ d, (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) =
                  ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (D₁ : ℝ))⁻¹) *
                    ((D₁.totient : ℝ))⁻¹ := by
                rw [hsqrt_D1, htot_D1]
                simp only [one_div, mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
                ring
              have hD1_tot_pos : (0 : ℝ) < (D₁.totient : ℝ) :=
                by exact_mod_cast Nat.totient_pos.mpr (by exact_mod_cast hD1_pos)
              have hinv_cmp : (D₁ : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (D₁ : ℝ))⁻¹ := by
                rw [Real.rpow_neg hN_pos.le, ← mul_inv]
                refine inv_anti₀ (by positivity) ?_
                calc (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (D₁ : ℝ)
                    ≤ Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) :=
                      mul_le_mul_of_nonneg_right hN4_le (Real.sqrt_nonneg _)
                  _ = (D₁ : ℝ) := Real.mul_self_sqrt hD1_pos.le
              calc ((N : ℝ) / (D₁ : ℝ)) * ((1 : ℝ) / (D₁.totient : ℝ))
                  = (N : ℝ) * ((D₁ : ℝ)⁻¹ * (D₁.totient : ℝ)⁻¹) := by ring
                _ ≤ (N : ℝ) * (((N : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (D₁ : ℝ))⁻¹) *
                      (D₁.totient : ℝ)⁻¹) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hinv_cmp (inv_nonneg.mpr hD1_tot_pos.le))
                      hN_pos.le
                _ = (N : ℝ) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) *
                      ∏ p ∈ d, (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
                    rw [hprod_eq_rhs]
                _ = (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
                      ∏ p ∈ d, (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) := by ring
          _ ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
                ∑ d ∈ S.powerset,
                  ∏ p ∈ d, (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) := by
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ ↦
                  Finset.prod_nonneg fun p hp ↦ by
                    have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
                      by exact_mod_cast (hS p (Finset.mem_powerset.mp hd hp)).two_le
                    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                    positivity) (by positivity)
          _ = (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
                ∏ p ∈ S, (1 + (1 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
              rw [Finset.prod_one_add]
          _ ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) * C_rankin :=
              mul_le_mul_of_nonneg_left (prod_one_add_sqrt_totient_le hS) (by positivity)
      calc _ ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) * C_rankin := hsum_gt
        _ = (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) * C_rankin *
              ((∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
               (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                (1 - (1 : ℝ) / (p : ℝ)))) := by
            rw [Finset.prod_inv_distrib, inv_mul_cancel₀ hprod_pos_le.ne', mul_one]
        _ ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) * C_rankin *
              (((8 * K / Real.log 2) * (N : ℝ) ^ (1 / 4 : ℝ)) *
               (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                (1 - (1 : ℝ) / (p : ℝ)))) := by
            gcongr
        _ = C_large_tail * (N : ℝ) *
              ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                (1 - (1 : ℝ) / (p : ℝ)) := by
            have hcancel : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) = 1 := by
              rw [← Real.rpow_add hN_pos]; norm_num
            calc _ = ((8 * K / Real.log 2) * C_rankin) * (N : ℝ) *
                    ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ)) *
                    (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                      (1 - (1 : ℝ) / (p : ℝ))) := by ring
              _ = _ := by rw [hcancel, mul_one]
    -- Main `T_le`: Fundamental Lemma sieve up to `z = N ^ (1/20)`
    let z : ℝ := (N : ℝ) ^ (1 / 20 : ℝ)
    have hz2 : (2 : ℝ) ≤ z := by
      have h2_20 : (2 : ℝ) ^ 20 ≤ (N : ℝ) := le_trans (by norm_num) hNR
      calc (2 : ℝ) = ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            exact_mod_cast h2_20
    let F_P := dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)
    let P : ℕ := ∏ p ∈ F_P, p
    have hF_P_primes : ∀ p ∈ F_P, p.Prime :=
      fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hP_sqf : Squarefree P := squarefree_finset_prod_primes hF_P_primes
    have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (hF_P_primes p hp).pos
    have hP_pf : P.primeFactors = F_P := by
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp_pr, hpP, _⟩
        obtain ⟨q, hqF, hpq⟩ := prime_dvd_finset_prod_mem hp_pr F_P hpP
        exact (Nat.prime_dvd_prime_iff_eq hp_pr (hF_P_primes q hqF)).mp hpq ▸ hqF
      · intro hp
        exact ⟨hF_P_primes p hp, Finset.dvd_prod_of_mem _ hp, hP_pos.ne'⟩
    have hP_dvd_dstar : P ∣ dstar := by
      refine nat_prod_dvd_of_pairwise_coprime F_P id ?_ fun p hp ↦ ?_
      · intro p₁ hp₁ p₂ hp₂ hne
        exact (Nat.coprime_primes (hF_P_primes p₁ hp₁) (hF_P_primes p₂ hp₂)).mpr hne
      · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hpz : ∀ p ∈ P.primeFactors, (p : ℝ) ≤ z := fun p hp ↦ by
      rw [hP_pf] at hp
      exact (Finset.mem_filter.mp hp).2
    have hP_prod_pos : 0 < ∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
      linarith
    have hP_inv_le :
        (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
          (K / Real.log 2) * (N : ℝ) ^ (1 / 20 : ℝ) := by
      have hsub : P.primeFactors ⊆
          P.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z + 1) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact Finset.mem_filter.mpr ⟨hp, hp2, (hpz p hp).trans_lt (by linarith)⟩
      have hprod_sub :
          (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
          ∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z + 1),
            (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
        refine prod_le_prod_of_subset_of_one_le_real hsub (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
            by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
          have : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
          positivity
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
            by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
            linarith
          have hle1 : 1 - (1 : ℝ) / (p : ℝ) ≤ 1 := by
            have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
            linarith
          exact (one_le_inv₀ hpos).mpr hle1
      have hs := prod_one_sub_inv_le_of_sieve hdim P (by norm_num : (2 : ℝ) ≤ 2)
        (by linarith : (2 : ℝ) ≤ z + 1)
      have hlog_z1 : Real.log (z + 1) ≤ z := by
        have h1 : Real.log (z + 1) ≤ (z + 1) - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        linarith
      calc _ ≤ K * (Real.log (z + 1) / Real.log 2) := hprod_sub.trans hs
        _ ≤ K * (z / Real.log 2) := by gcongr
        _ = (K / Real.log 2) * (N : ℝ) ^ (1 / 20 : ℝ) := by simp only [z]; ring
    have hP_to_D :
        ∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) ≤
          40 * K * ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
            (1 - (1 : ℝ) / (p : ℝ)) := by
      have hz_le_D : z ≤ D := by
        have hz_le_N2 : z ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hN_half_le_D : (N : ℝ) / 2 ≤ D := by linarith
        have hsqrt_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 2 := by
          have h1 : 4 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          have h2 : (Real.sqrt (N : ℝ)) ^ 2 ≤ ((N : ℝ) / 2) ^ 2 := by
            rw [Real.sq_sqrt hN_pos.le]; linarith
          have h3 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp h2
          rwa [Real.sqrt_eq_rpow] at h3
        exact hz_le_N2.trans (hsqrt_le.trans hN_half_le_D)
      have hF_sub_D : F_P ⊆ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D) := by
        intro p hp
        obtain ⟨hp_d, hpz'⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hp_d, hpz'.trans hz_le_D⟩
      have hsdiff_sub :
          (dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D)) \ F_P ⊆
            dstar.primeFactors.filter (fun p : ℕ ↦ z ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (N : ℝ)) := by
        intro p hp
        obtain ⟨hp_D, hnp⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hp_d, hpD⟩ := Finset.mem_filter.mp hp_D
        have hzp : z < (p : ℝ) := by
          by_contra hle
          exact hnp (Finset.mem_filter.mpr ⟨hp_d, not_lt.mp hle⟩)
        exact Finset.mem_filter.mpr ⟨hp_d, hzp.le, by linarith⟩
      have htail_inv_le :
          (∏ p ∈ (dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D)) \ F_P,
            (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤ 40 * K := by
        have hprod_sub :
            (∏ p ∈ (dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D)) \ F_P,
              (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
            ∏ p ∈ dstar.primeFactors.filter
                (fun p : ℕ ↦ z ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (N : ℝ)),
              (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          refine prod_le_prod_of_subset_of_one_le_real hsdiff_sub (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).two_le
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
            have : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
            positivity
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
              by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
              have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
              linarith
            have hle1 : 1 - (1 : ℝ) / (p : ℝ) ≤ 1 := by
              have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
              linarith
            exact (one_le_inv₀ hpos).mpr hle1
        have hs := prod_one_sub_inv_le_of_sieve hdim dstar hz2 (by linarith : z ≤ 2 * (N : ℝ))
        have hlog_z : Real.log z = (1 / 20 : ℝ) * Real.log (N : ℝ) :=
          Real.log_rpow hN_pos _
        have hlog_2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
          have h2N_le : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          have h1 := Real.log_le_log (by positivity) h2N_le
          rwa [Real.log_pow, Nat.cast_ofNat] at h1
        have hlogz_pos : 0 < Real.log z := by
          rw [hlog_z]; positivity
        have hdiv_le : Real.log (2 * (N : ℝ)) / Real.log z ≤ 40 := by
          rw [div_le_iff₀ hlogz_pos, hlog_z]
          linarith
        calc _ ≤ K * (Real.log (2 * (N : ℝ)) / Real.log z) := hprod_sub.trans hs
          _ ≤ K * 40 := by gcongr
          _ = 40 * K := mul_comm K 40
      have hsplit_prod :
          ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D), (1 - (1 : ℝ) / (p : ℝ)) =
            (∏ p ∈ F_P, (1 - (1 : ℝ) / (p : ℝ))) *
              (∏ p ∈ (dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D)) \ F_P,
                (1 - (1 : ℝ) / (p : ℝ))) :=
        (Finset.prod_sdiff hF_sub_D).symm.trans (mul_comm _ _)
      have hsdiff_pos :
          0 < ∏ p ∈ (dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D)) \ F_P,
            (1 - (1 : ℝ) / (p : ℝ)) := by
        refine Finset.prod_pos fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
        linarith
      have hF_P_nn : 0 ≤ ∏ p ∈ F_P, (1 - (1 : ℝ) / (p : ℝ)) := by
        rw [← hP_pf]; exact hP_prod_pos.le
      rw [hP_pf]
      calc ∏ p ∈ F_P, (1 - (1 : ℝ) / (p : ℝ))
          = (∏ p ∈ F_P, (1 - (1 : ℝ) / (p : ℝ))) *
              ((∏ p ∈ (dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D)) \ F_P,
                (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
               (∏ p ∈ (dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D)) \ F_P,
                (1 - (1 : ℝ) / (p : ℝ)))) := by
            rw [Finset.prod_inv_distrib, inv_mul_cancel₀ hsdiff_pos.ne', mul_one]
        _ ≤ (∏ p ∈ F_P, (1 - (1 : ℝ) / (p : ℝ))) * (40 * K *
              ∏ p ∈ (dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D)) \ F_P,
                (1 - (1 : ℝ) / (p : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hF_P_nn
            exact mul_le_mul_of_nonneg_right htail_inv_le hsdiff_pos.le
        _ = 40 * K * ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)) := by rw [hsplit_prod]; ring
    have hmain_le :
        (∑ d ∈ T_le,
          (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) *
            ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ))) ≤
          C_large_main * (N : ℝ) *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)) := by
      have hterm_le : ∀ d ∈ T_le,
          (((Finset.Icc 1 (N / ∏ p ∈ d, p)).filter (fun k ↦ Nat.Coprime k dstar)).card : ℝ) ≤
            (1 + C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) + K / Real.log 2) *
              ((N : ℝ) / ((∏ p ∈ d, p : ℕ) : ℝ)) *
              ∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := fun d hd ↦ by
        have hd_mem := Finset.mem_filter.mp hd
        have hd_sub := Finset.mem_powerset.mp hd_mem.1
        have hD₁_pos : 0 < ∏ p ∈ d, p := Finset.prod_pos fun p hp ↦ (hS p (hd_sub hp)).pos
        have hD₁_sq : ((∏ p ∈ d, p : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hd_mem.2
        exact sieve_main_card_le hK1 hC_FL_pos hdim hFL hNR hP_sqf hP_pos hP_dvd_dstar hpz
          hP_prod_pos hP_inv_le hz2 hD₁_pos hD₁_sq
      calc _ ≤ ∑ d ∈ T_le,
              ((1 + C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) + K / Real.log 2) *
                ((N : ℝ) / ((∏ p ∈ d, p : ℕ) : ℝ)) *
                ∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
              ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ)) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            exact mul_le_mul_of_nonneg_right (hterm_le d hd) (by positivity)
        _ = (1 + C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) + K / Real.log 2) * (N : ℝ) *
              (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
              ∑ d ∈ T_le, (1 : ℝ) / ((∏ p ∈ d, p : ℕ) * ((∏ p ∈ d, p : ℕ).totient : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            ring
        _ ≤ (1 + C_FL * (3 : ℝ) ^ (-(3 : ℝ) / 2) + K / Real.log 2) * (N : ℝ) *
              (40 * K * ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                (1 - (1 : ℝ) / (p : ℝ))) *
              Real.exp 1 := by
            have hsum_Tle :
                ∑ d ∈ T_le, (1 : ℝ) / ((∏ p ∈ d, p : ℕ) * ((∏ p ∈ d, p : ℕ).totient : ℝ)) ≤
                  Real.exp 1 :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ by positivity)).trans (sum_one_div_totient_div_le hS)
            gcongr
        _ = C_large_main * (N : ℝ) *
              ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                (1 - (1 : ℝ) / (p : ℝ)) := by simp only [C_large_main]; ring
    calc _ ≤ (C_large_main * (N : ℝ) *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))) +
          (C_large_tail * (N : ℝ) *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))) := add_le_add hmain_le htail_le
      _ = (C_large_main + C_large_tail) * (N : ℝ) *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)) := by ring
      _ ≤ C_S * (N : ℝ) *
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)) := by
          gcongr; exact le_max_right _ _


end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
