module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.SinglePrimeSplits

/-!
# Dyadic-Block Tail Bounds and Dyadic-Box Bilinear Compression

This module establishes the finitary dyadic-block $p^{-6/5}$ tail bound
`sum_rpow_neg_six_fifths_le`, Euler-totient fiber cancellation, and the dyadic-box bilinear
edge-weight inequality `dyadicBox_bilinear_bound` used in the Koukoulopoulos–Maynard proof of the
Duffin–Schaeffer conjecture.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with dyadic-box bilinear compression bounds.

## Main results

- `GCDGraphCore.sum_rpow_neg_six_fifths_le`
- `GCDGraphCore.dyadicBox_bilinear_bound`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
-/

public section

open Finset

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

/-! ### Section 2: Dyadic-Block Tail Bounds and Dyadic-Box Compression -/

section DyadicBoxBounds

private lemma rpow_neg_le_of_le {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_le_rpow ha.le hab hs)

private lemma inv_le_half_of_two_le {p : ℕ} (hp : 2 ≤ p) : (p : ℝ)⁻¹ ≤ 1 / 2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h_ui := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h_inter_nn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a :=
      Finset.sum_nonneg fun a ha ↦ hf i (Finset.mem_insert_self i s) a (Finset.mem_inter.mp ha).1
    have h_s : ∑ a ∈ s.biUnion t, f a ≤ ∑ j ∈ s, ∑ a ∈ t j, f a :=
      ih fun j hj a ha ↦ hf j (Finset.mem_insert_of_mem hj) a ha
    linarith

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma prod_primeFactors_one_sub_inv_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = (q : ℝ) / (q.totient : ℝ) := by
  have htotQ : (q.totient : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) := by
    simpa [one_div] using Nat.totient_eq_mul_prod_factors q
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg ((↑) : ℚ → ℝ) htotQ
    push_cast at this
    exact this
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot0 : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hprod0 : (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at htot; exact htot0 htot
  rw [Finset.prod_inv_distrib, htot]
  field_simp [hq0, hprod0]

/-- Finitary dyadic-block tail bound: if every element `p ∈ S` satisfies `P₀ ≤ p` with `1 ≤ P₀`,
then `∑ p ∈ S, (p : ℝ) ^ (-(6 / 5 : ℝ)) ≤ 8 * (P₀ : ℝ) ^ (-(1 / 5 : ℝ))`. -/
theorem sum_rpow_neg_six_fifths_le (S : Finset ℕ) {P₀ : ℕ} (hP₀ : 1 ≤ P₀)
    (hS : ∀ p ∈ S, P₀ ≤ p) :
    ∑ p ∈ S, (p : ℝ) ^ (-(6 / 5 : ℝ)) ≤ 8 * (P₀ : ℝ) ^ (-(1 / 5 : ℝ)) := by
  by_cases hSne : S.Nonempty
  · let M : ℕ := S.sup id
    let K : ℕ := M + 1
    have hK_bd : M < 2 ^ K * P₀ := by
      have h2K : M < 2 ^ K := lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.lt_pow_self (by norm_num)).le
      exact lt_of_lt_of_le h2K (Nat.le_mul_of_pos_right _ hP₀)
    have hsub : S ⊆ (Finset.range K).biUnion
        (fun k ↦ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀)) := by
      intro p hp
      have hp_lo : P₀ ≤ p := hS p hp
      have hp_hi : p ≤ M := Finset.le_sup (f := id) hp
      let q : ℕ := p / P₀
      have hq_pos : 1 ≤ q := Nat.div_pos hp_lo hP₀
      let k : ℕ := Nat.log 2 q
      have hk_lo : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hk_hi : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
      have hp_lo' : 2 ^ k * P₀ ≤ p :=
        (Nat.mul_le_mul_right P₀ hk_lo).trans (Nat.div_mul_le_self p P₀)
      have hp_hi' : p < 2 ^ (k + 1) * P₀ := by
        have h1 : p < (q + 1) * P₀ := by
          rw [add_mul, one_mul]
          exact Nat.lt_div_mul_add hP₀
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right P₀ hk_hi)
      have hk_lt : k < K := by
        have h2k_lt : 2 ^ k < 2 ^ K := by
          have : 2 ^ k * P₀ < 2 ^ K * P₀ := lt_of_le_of_lt hp_lo' (lt_of_le_of_lt hp_hi hK_bd)
          exact Nat.lt_of_mul_lt_mul_right this
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2k_lt
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_Ico.mpr ⟨hp_lo', hp_hi'⟩⟩
    have hsum1 : ∑ p ∈ S, (p : ℝ) ^ (-(6 / 5 : ℝ)) ≤
        ∑ k ∈ Finset.range K,
          ∑ n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀), (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ?_
      exact sum_biUnion_le_of_nonneg _ _ _ fun _ _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hblock : ∀ k : ℕ,
        ∑ n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀), (n : ℝ) ^ (-(6 / 5 : ℝ)) ≤
          (P₀ : ℝ) ^ (-(1 / 5 : ℝ)) * ((2 : ℝ) ^ (-(1 / 5 : ℝ))) ^ k := by
      intro k
      have hk_pos : (0 : ℝ) < ((2 ^ k * P₀ : ℕ) : ℝ) := by positivity
      have hterm : ∀ n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀),
          (n : ℝ) ^ (-(6 / 5 : ℝ)) ≤ ((2 ^ k * P₀ : ℕ) : ℝ) ^ (-(6 / 5 : ℝ)) := by
        intro n hn
        have hn_lo : ((2 ^ k * P₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp hn).1
        exact rpow_neg_le_of_le hk_pos hn_lo (by norm_num)
      have hcard : (Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀)).card = 2 ^ k * P₀ := by
        rw [Nat.card_Ico, pow_succ', two_mul, add_mul, Nat.add_sub_cancel_left]
      calc
        ∑ n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀), (n : ℝ) ^ (-(6 / 5 : ℝ))
            ≤ ∑ _n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀),
                ((2 ^ k * P₀ : ℕ) : ℝ) ^ (-(6 / 5 : ℝ)) := Finset.sum_le_sum hterm
        _ = ((2 ^ k * P₀ : ℕ) : ℝ) * ((2 ^ k * P₀ : ℕ) : ℝ) ^ (-(6 / 5 : ℝ)) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = ((2 ^ k * P₀ : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one ((2 ^ k * P₀ : ℕ) : ℝ)]
              rw [← Real.rpow_add hk_pos]; norm_num
        _ = (P₀ : ℝ) ^ (-(1 / 5 : ℝ)) * ((2 : ℝ) ^ (-(1 / 5 : ℝ))) ^ k := by
              push_cast
              rw [Real.mul_rpow (pow_nonneg (by norm_num) k) (Nat.cast_nonneg P₀),
                ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 5 : ℝ))) k, ← Real.rpow_mul (by norm_num)]
              ring_nf
    have hr_lt : (2 : ℝ) ^ (-(1 / 5 : ℝ)) < 7 / 8 := by
      have h78 : ((8 / 7 : ℝ) ^ (5 : ℕ)) < (2 : ℝ) := by norm_num
      have hpow78 := Real.rpow_lt_rpow (by positivity) h78 (by norm_num : (0 : ℝ) < 1 / 5)
      have hl : ((8 / 7 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 8 / 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hl] at hpow78
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num; linarith)
    let r : ℝ := (2 : ℝ) ^ (-(1 / 5 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ 8 := by
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have h1 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [h1]
      have hnum : 1 - r ^ K ≤ 1 := by linarith [pow_nonneg hr_pos.le K]
      have hden : (1 / 8 : ℝ) ≤ 1 - r := by linarith
      calc
        (1 - r ^ K) / (1 - r) ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ 1 / (1 / 8) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
        _ = 8 := by norm_num
    have hP₀_nn : 0 ≤ (P₀ : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg P₀) _
    calc
      ∑ p ∈ S, (p : ℝ) ^ (-(6 / 5 : ℝ))
          ≤ ∑ k ∈ Finset.range K, (P₀ : ℝ) ^ (-(1 / 5 : ℝ)) * r ^ k :=
            hsum1.trans (Finset.sum_le_sum fun k _ ↦ hblock k)
      _ = (P₀ : ℝ) ^ (-(1 / 5 : ℝ)) * ∑ k ∈ Finset.range K, r ^ k := by rw [← Finset.mul_sum]
      _ ≤ (P₀ : ℝ) ^ (-(1 / 5 : ℝ)) * 8 := mul_le_mul_of_nonneg_left hgeom hP₀_nn
      _ = 8 * (P₀ : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg P₀) _)

private lemma div_totient_le_of_primeFactors_subset {v mNeg : ℕ} (hv : 1 ≤ v) (hm : 1 ≤ mNeg)
    {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) {r₀ : ℕ → ℕ}
    (hdvd : mNeg ∣ ∏ p ∈ R, p ^ r₀ p)
    (hcov : ∀ p ∈ R, 1 ≤ r₀ p → p ∈ v.primeFactors ∪ mNeg.primeFactors) :
    (v.totient : ℝ) / (v : ℝ) ≤
      (∏ p ∈ R.filter (fun p ↦ 1 ≤ r₀ p), (1 - (p : ℝ)⁻¹)⁻¹)⁻¹ *
        ((mNeg : ℝ) / (mNeg.totient : ℝ)) := by
  let Rpos : Finset ℕ := R.filter (fun p ↦ 1 ≤ r₀ p)
  have hM_inv : (∏ p ∈ Rpos, (1 - (p : ℝ)⁻¹)⁻¹)⁻¹ = ∏ p ∈ Rpos, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ inv_inv _
  have hv_eq : (v.totient : ℝ) / (v : ℝ) = ∏ p ∈ v.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hv_prod := prod_primeFactors_one_sub_inv_eq_div_totient hv
    have hinv := congrArg Inv.inv hv_prod
    rw [inv_div] at hinv
    rw [← hinv, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ inv_inv _
  have hm_eq : (mNeg : ℝ) / (mNeg.totient : ℝ) =
      ∏ p ∈ mNeg.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    (prod_primeFactors_one_sub_inv_eq_div_totient hm).symm
  have hm_sub : mNeg.primeFactors ⊆ Rpos := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ ∏ q ∈ R, q ^ r₀ q := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    obtain ⟨q, hqR, hq_dvd⟩ := prime_dvd_finset_prod hp_prime R (fun q ↦ q ^ r₀ q) hp_dvd
    have hqr_pos : 1 ≤ r₀ q := by
      by_contra h0
      have hr0 : r₀ q = 0 := by omega
      rw [hr0, pow_zero] at hq_dvd
      exact hp_prime.not_dvd_one hq_dvd
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime (hR q hqR)).mp
      (hp_prime.dvd_of_dvd_pow hq_dvd)
    subst hpq
    exact Finset.mem_filter.mpr ⟨hqR, hqr_pos⟩
  have hcancel : (∏ p ∈ Rpos, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ mNeg.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) =
      ∏ p ∈ Rpos \ mNeg.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_sdiff hm_sub, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∏ p ∈ mNeg.primeFactors, (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹ = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have hne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
        have := inv_le_half_of_two_le hp2; linarith
      exact mul_inv_cancel₀ hne
    rw [h1, mul_one]
  have hsub_v : Rpos \ mNeg.primeFactors ⊆ v.primeFactors := by
    intro p hp
    have hpR := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
    have hpm := (Finset.mem_sdiff.mp hp).2
    rcases Finset.mem_union.mp (hcov p hpR.1 hpR.2) with hv_mem | hm_mem
    · exact hv_mem
    · exact absurd hm_mem hpm
  rw [hM_inv, hv_eq, hm_eq, hcancel, ← Finset.prod_sdiff hsub_v]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p hp ↦ ?_) (Finset.prod_le_one₀ ?_ ?_)
  · have := inv_le_half_of_two_le (Nat.prime_of_mem_primeFactors (hsub_v hp)).two_le; linarith
  · intro p hp
    have := inv_le_half_of_two_le (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
    linarith
  · intro p _
    have hp_pos : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    linarith

private lemma sum_prime_pow_inv_totient_le {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∑ a ∈ Finset.range (r + 1), ((p ^ a).totient : ℝ)⁻¹ ≤
      (1 - (p : ℝ)⁻¹)⁻¹ * (1 + 2 / (p : ℝ) ^ 2) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1p_inv : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.totient_one, Nat.cast_one, inv_one]
  have htail : ∑ a ∈ Finset.range r, ((p ^ (a + 1)).totient : ℝ)⁻¹ ≤
      (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    have hterm : ∀ a : ℕ, ((p ^ (a + 1)).totient : ℝ)⁻¹ =
        ((p : ℝ) - 1)⁻¹ * ((p : ℝ)⁻¹) ^ a := fun a ↦ by
      rw [Nat.totient_prime_pow hp (Nat.succ_pos a), Nat.succ_sub_one]
      push_cast [hp.one_le]
      rw [mul_inv, inv_pow]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hgeom : ∑ a ∈ Finset.range r, ((p : ℝ)⁻¹) ^ a ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hp_inv_lt : (p : ℝ)⁻¹ < 1 := by
        have := inv_le_half_of_two_le hp.two_le; linarith
      rw [geom_sum_eq hp_inv_lt.ne]
      have h1 : (((p : ℝ)⁻¹) ^ r - 1) / ((p : ℝ)⁻¹ - 1) =
          (1 - ((p : ℝ)⁻¹) ^ r) / (1 - (p : ℝ)⁻¹) := by
        rw [← neg_sub (1 : ℝ) ((p : ℝ)⁻¹ ^ r), ← neg_sub (1 : ℝ) (p : ℝ)⁻¹, neg_div_neg_eq]
      rw [h1]
      have hnum : 1 - ((p : ℝ)⁻¹) ^ r ≤ 1 := by linarith [pow_nonneg (inv_nonneg.mpr hp_pos.le) r]
      have hden : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      calc
        (1 - ((p : ℝ)⁻¹) ^ r) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
          div_le_div_of_nonneg_right hnum hden.le
        _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp [hp_pos.ne', hp1_pos.ne']
    calc
      ((p : ℝ) - 1)⁻¹ * ∑ a ∈ Finset.range r, ((p : ℝ)⁻¹) ^ a
          ≤ ((p : ℝ) - 1)⁻¹ * ((p : ℝ) / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hp1_pos.le)
      _ = (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by field_simp
  rw [h1p_inv]
  have hdiff : (p : ℝ) / ((p : ℝ) - 1) * (1 + 2 / (p : ℝ) ^ 2) -
      (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) =
      ((p : ℝ) - 2) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
    field_simp; ring
  have hdiff_nn : 0 ≤ ((p : ℝ) - 2) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

private lemma sum_divisors_inv_totient_le {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ 10 ^ 200 ≤ p) (r₀ : ℕ → ℕ) :
    ∑ d ∈ (∏ p ∈ R, p ^ r₀ p).divisors, (d.totient : ℝ)⁻¹ ≤
      2 * ∏ p ∈ R.filter (fun p ↦ 1 ≤ r₀ p), (1 - (p : ℝ)⁻¹)⁻¹ := by
  let Rpos : Finset ℕ := R.filter (fun p ↦ 1 ≤ r₀ p)
  have hB_eq : ∏ p ∈ R, p ^ r₀ p = ∏ p ∈ Rpos, p ^ r₀ p := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not R (fun p ↦ 1 ≤ r₀ p) (fun p ↦ p ^ r₀ p)
    have hnot : ∏ p ∈ R.filter (fun p ↦ ¬ 1 ≤ r₀ p), p ^ r₀ p = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have h0 : r₀ p = 0 := by have := (Finset.mem_filter.mp hp).2; omega
      rw [h0, pow_zero]
    rw [hnot, mul_one] at hsplit
    exact hsplit.symm
  rw [hB_eq]
  have hprod_ind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ d ∈ (∏ p ∈ S, p ^ r₀ p).divisors, (d.totient : ℝ)⁻¹ ≤
        ∏ p ∈ S, ((1 - (p : ℝ)⁻¹)⁻¹ * (1 + 2 / (p : ℝ) ^ 2)) := by
    intro S hS_prime
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
      have hp_prime : p.Prime := hS_prime p (Finset.mem_insert_self p S)
      have hS_prime' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS_prime q (Finset.mem_insert_of_mem hq)
      let B : ℕ := ∏ q ∈ S, q ^ r₀ q
      have hcop : Nat.Coprime (p ^ r₀ p) B := by
        refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq ↦ ?_)
        refine Nat.Coprime.pow_right _ ?_
        have hne : p ≠ q := fun h ↦ hpS (h ▸ hq)
        exact (hp_prime.coprime_iff_not_dvd).mpr fun hdvd ↦
          hne ((Nat.prime_dvd_prime_iff_eq hp_prime (hS_prime' q hq)).mp hdvd)
      have hp_pos : 0 < p ^ r₀ p := pow_pos hp_prime.pos _
      have hB_pos : 0 < B := Finset.prod_pos fun q hq ↦ pow_pos (hS_prime' q hq).pos _
      have hdiv_le : ∑ d ∈ (p ^ r₀ p * B).divisors, (d.totient : ℝ)⁻¹ ≤
          (∑ d₁ ∈ (p ^ r₀ p).divisors, (d₁.totient : ℝ)⁻¹) *
            (∑ d₂ ∈ B.divisors, (d₂.totient : ℝ)⁻¹) := by
        let g : ℕ → ℕ × ℕ := fun d ↦ (Nat.gcd d (p ^ r₀ p), Nat.gcd d B)
        have hg_mem : ∀ d ∈ (p ^ r₀ p * B).divisors,
            g d ∈ (p ^ r₀ p).divisors ×ˢ B.divisors := fun d _ ↦
          Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hp_pos.ne'⟩,
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hB_pos.ne'⟩⟩
        have hg_eq : ∀ d ∈ (p ^ r₀ p * B).divisors,
            (d.totient : ℝ)⁻¹ = ((g d).1.totient : ℝ)⁻¹ * ((g d).2.totient : ℝ)⁻¹ := by
          intro d hd
          have hdvd := (Nat.mem_divisors.mp hd).1
          have hmul_d : d = (g d).1 * (g d).2 := by
            have hgcd := hcop.gcd_mul d
            rw [Nat.gcd_eq_left hdvd] at hgcd
            dsimp only [g]
            exact hgcd
          have hcop_g : Nat.Coprime (g d).1 (g d).2 :=
            (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
              (Nat.gcd_dvd_right _ _)
          conv_lhs => rw [hmul_d, Nat.totient_mul hcop_g]
          push_cast
          rw [mul_inv]
        have hg_inj : ∀ d₁ ∈ (p ^ r₀ p * B).divisors, ∀ d₂ ∈ (p ^ r₀ p * B).divisors,
            g d₁ = g d₂ → d₁ = d₂ := by
          intro d₁ hd₁ d₂ hd₂ heq
          have h1 : d₁ = (g d₁).1 * (g d₁).2 := by
            have hgcd := hcop.gcd_mul d₁
            rw [Nat.gcd_eq_left (Nat.mem_divisors.mp hd₁).1] at hgcd
            dsimp only [g]
            exact hgcd
          have h2 : d₂ = (g d₂).1 * (g d₂).2 := by
            have hgcd := hcop.gcd_mul d₂
            rw [Nat.gcd_eq_left (Nat.mem_divisors.mp hd₂).1] at hgcd
            dsimp only [g]
            exact hgcd
          have h1g := congrArg Prod.fst heq
          have h2g := congrArg Prod.snd heq
          rw [h1, h2, h1g, h2g]
        calc
          ∑ d ∈ (p ^ r₀ p * B).divisors, (d.totient : ℝ)⁻¹
              = ∑ d ∈ (p ^ r₀ p * B).divisors,
                  ((g d).1.totient : ℝ)⁻¹ * ((g d).2.totient : ℝ)⁻¹ :=
                Finset.sum_congr rfl hg_eq
          _ ≤ ∑ x ∈ (p ^ r₀ p).divisors ×ˢ B.divisors,
                (x.1.totient : ℝ)⁻¹ * (x.2.totient : ℝ)⁻¹ := by
                rw [← Finset.sum_image
                  (f := fun x : ℕ × ℕ ↦ (x.1.totient : ℝ)⁻¹ * (x.2.totient : ℝ)⁻¹) hg_inj]
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun x hx ↦ by
                    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
                    exact hg_mem d hd)
                  fun _ _ _ ↦ by positivity
          _ = (∑ d₁ ∈ (p ^ r₀ p).divisors, (d₁.totient : ℝ)⁻¹) *
                (∑ d₂ ∈ B.divisors, (d₂.totient : ℝ)⁻¹) := by
                rw [Finset.sum_product]
                dsimp only
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [← Finset.mul_sum]
      have hp_bd : ∑ d₁ ∈ (p ^ r₀ p).divisors, (d₁.totient : ℝ)⁻¹ ≤
          (1 - (p : ℝ)⁻¹)⁻¹ * (1 + 2 / (p : ℝ) ^ 2) := by
        rw [Nat.sum_divisors_prime_pow hp_prime]
        exact sum_prime_pow_inv_totient_le hp_prime (r₀ p)
      rw [Finset.prod_insert hpS]
      refine hdiv_le.trans ?_
      rw [Finset.prod_insert hpS]
      exact mul_le_mul hp_bd (ih hS_prime') (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by
          have : 0 < 1 - (p : ℝ)⁻¹ := by
            have := inv_le_half_of_two_le hp_prime.two_le; linarith
          positivity)
  have hbase := hprod_ind Rpos fun p hp ↦ (hR p (Finset.mem_filter.mp hp).1).1
  rw [Finset.prod_mul_distrib] at hbase
  have hprod_two : ∏ p ∈ Rpos, (1 + 2 / (p : ℝ) ^ 2) ≤ 2 := by
    have hterm_exp : ∀ p ∈ Rpos, (1 + 2 / (p : ℝ) ^ 2 : ℝ) ≤ Real.exp (2 / (p : ℝ) ^ 2) := by
      intro p _
      linarith [Real.add_one_le_exp (2 / (p : ℝ) ^ 2)]
    have hprod_le : ∏ p ∈ Rpos, (1 + 2 / (p : ℝ) ^ 2 : ℝ) ≤
        Real.exp (∑ p ∈ Rpos, 2 / (p : ℝ) ^ 2) := by
      calc
        ∏ p ∈ Rpos, (1 + 2 / (p : ℝ) ^ 2 : ℝ)
            ≤ ∏ p ∈ Rpos, Real.exp (2 / (p : ℝ) ^ 2) := by
              gcongr with p hp
              exact hterm_exp p hp
        _ = Real.exp (∑ p ∈ Rpos, 2 / (p : ℝ) ^ 2) := (Real.exp_sum Rpos _).symm
    have hsum_le : ∑ p ∈ Rpos, 2 / (p : ℝ) ^ 2 ≤ 1 / 2 := by
      have hterm2 : ∀ p ∈ Rpos, 2 / (p : ℝ) ^ 2 ≤
          2 * ((10 : ℝ) ^ (200 : ℕ)) ^ (-(4 / 5 : ℝ)) * (p : ℝ) ^ (-(6 / 5 : ℝ)) := by
        intro p hp
        have hp_ge : (10 : ℝ) ^ (200 : ℕ) ≤ (p : ℝ) := by
          exact_mod_cast (hR p (Finset.mem_filter.mp hp).1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        have h45 : (p : ℝ) ^ (-(4 / 5 : ℝ)) ≤ ((10 : ℝ) ^ (200 : ℕ)) ^ (-(4 / 5 : ℝ)) :=
          rpow_neg_le_of_le (by positivity) hp_ge (by norm_num)
        have h2eq : 2 / (p : ℝ) ^ 2 =
            2 * ((p : ℝ) ^ (-(4 / 5 : ℝ)) * (p : ℝ) ^ (-(6 / 5 : ℝ))) := by
          rw [← Real.rpow_add hp_pos]
          have : -(4 / 5 : ℝ) + -(6 / 5 : ℝ) = -2 := by norm_num
          rw [this, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
            zpow_two, div_eq_mul_inv, sq]
        rw [h2eq]
        have := mul_le_mul_of_nonneg_right h45 (Real.rpow_nonneg hp_pos.le (-(6 / 5 : ℝ)))
        linarith
      have h65 := sum_rpow_neg_six_fifths_le Rpos (by norm_num : 1 ≤ 10 ^ 200)
        fun p hp ↦ (hR p (Finset.mem_filter.mp hp).1).2
      calc
        ∑ p ∈ Rpos, 2 / (p : ℝ) ^ 2
            ≤ ∑ p ∈ Rpos,
                2 * ((10 : ℝ) ^ (200 : ℕ)) ^ (-(4 / 5 : ℝ)) * (p : ℝ) ^ (-(6 / 5 : ℝ)) :=
              Finset.sum_le_sum hterm2
        _ = 2 * ((10 : ℝ) ^ (200 : ℕ)) ^ (-(4 / 5 : ℝ)) *
              ∑ p ∈ Rpos, (p : ℝ) ^ (-(6 / 5 : ℝ)) := by
              rw [← Finset.mul_sum]
        _ ≤ 2 * ((10 : ℝ) ^ (200 : ℕ)) ^ (-(4 / 5 : ℝ)) *
              (8 * ((10 ^ 200 : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left h65 (by positivity)
        _ = 16 / (10 : ℝ) ^ (200 : ℕ) := by
              have h10 : ((10 ^ 200 : ℕ) : ℝ) = (10 : ℝ) ^ (200 : ℕ) := by
                rw [Nat.cast_pow, Nat.cast_ofNat]
              rw [h10]
              have hadd : ((10 : ℝ) ^ (200 : ℕ)) ^ (-(4 / 5 : ℝ)) *
                  ((10 : ℝ) ^ (200 : ℕ)) ^ (-(1 / 5 : ℝ)) = ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
                rw [← Real.rpow_add (by positivity)]
                norm_num
              calc
                2 * ((10 : ℝ) ^ (200 : ℕ)) ^ (-(4 / 5 : ℝ)) *
                    (8 * ((10 : ℝ) ^ (200 : ℕ)) ^ (-(1 / 5 : ℝ)))
                    = 16 * (((10 : ℝ) ^ (200 : ℕ)) ^ (-(4 / 5 : ℝ)) *
                        ((10 : ℝ) ^ (200 : ℕ)) ^ (-(1 / 5 : ℝ))) := by ring
                _ = 16 / (10 : ℝ) ^ (200 : ℕ) := by rw [hadd, div_eq_mul_inv]
        _ ≤ 1 / 2 := by norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact hprod_le.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp_half)
  have hM_nn : 0 ≤ ∏ p ∈ Rpos, (1 - (p : ℝ)⁻¹)⁻¹ := by
    refine Finset.prod_nonneg fun p hp ↦ ?_
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_half_of_two_le (hR p (Finset.mem_filter.mp hp).1).1.two_le
    have hpos : 0 ≤ 1 - (p : ℝ)⁻¹ := by linarith
    exact inv_nonneg.mpr hpos
  calc
    ∑ d ∈ (∏ p ∈ Rpos, p ^ r₀ p).divisors, (d.totient : ℝ)⁻¹
        ≤ (∏ p ∈ Rpos, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ Rpos, (1 + 2 / (p : ℝ) ^ 2)) := by
          linarith
    _ ≤ (∏ p ∈ Rpos, (1 - (p : ℝ)⁻¹)⁻¹) * 2 := mul_le_mul_of_nonneg_left hprod_two hM_nn
    _ = 2 * ∏ p ∈ Rpos, (1 - (p : ℝ)⁻¹)⁻¹ := by ring

private lemma dyadic_fiber_mass_le {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v)
    {μ : ℕ → ℝ} {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 10 ^ 200 ≤ p) (r₀ : ℕ → ℕ)
    {mPos mNeg : ℕ → ℕ}
    (hm_inj : ∀ v₁ ∈ V, ∀ v₂ ∈ V, mPos v₁ = mPos v₂ → mNeg v₁ = mNeg v₂ → v₁ = v₂)
    (hm_bd : ∀ v ∈ V, 1 ≤ mPos v ∧ 1 ≤ mNeg v ∧ mNeg v ∣ ∏ p ∈ R, p ^ r₀ p ∧
      ∀ p ∈ R, 1 ≤ r₀ p → p ∈ v.primeFactors ∪ (mNeg v).primeFactors)
    (b : ℕ × ℤ) :
    ∑ v ∈ (V.filter (fun v ↦ 0 < μ v)).filter
        (fun v ↦ (Nat.log 2 (mPos v),
          ⌊Real.logb 2 (((v : ℝ) / (v.totient : ℝ) * μ v) * (mNeg v : ℝ))⌋) = b), μ v ≤
      4 * (2 : ℝ) ^ ((b.1 : ℤ) + b.2) := by
  let Vpos : Finset ℕ := V.filter (fun v ↦ 0 < μ v)
  let ψV : ℕ → ℝ := fun v ↦ (v : ℝ) / (v.totient : ℝ) * μ v
  let boxV : ℕ → ℕ × ℤ := fun v ↦ (Nat.log 2 (mPos v), ⌊Real.logb 2 (ψV v * (mNeg v : ℝ))⌋)
  let Vf : Finset ℕ := Vpos.filter (fun v ↦ boxV v = b)
  let Rpos : Finset ℕ := R.filter (fun p ↦ 1 ≤ r₀ p)
  let M₀ : ℝ := ∏ p ∈ Rpos, (1 - (p : ℝ)⁻¹)⁻¹
  have hM₀_pos : 0 < M₀ := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_half_of_two_le (hR p (Finset.mem_filter.mp hp).1).1.two_le
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    exact inv_pos.mpr hpos
  have hterm : ∀ v ∈ Vf, μ v ≤ M₀⁻¹ * (2 : ℝ) ^ (b.2 + 1) / ((mNeg v).totient : ℝ) := by
    intro v hv_f
    have hv_mem := (Finset.mem_filter.mp hv_f).1
    have hvV := (Finset.mem_filter.mp hv_mem).1
    have hv_pos := (Finset.mem_filter.mp hv_mem).2
    have hbox := (Finset.mem_filter.mp hv_f).2
    have hv1 := hV v hvV
    have hmb := hm_bd v hvV
    have htot_pos : (0 : ℝ) < (v.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv1
    have hψ_pos : 0 < ψV v := mul_pos (div_pos (by positivity) htot_pos) hv_pos
    have hm_tot_pos : (0 : ℝ) < ((mNeg v).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hmb.2.1
    have h2_hi : ψV v * (mNeg v : ℝ) < (2 : ℝ) ^ (b.2 + 1) := by
      have hfl := Int.lt_floor_add_one (Real.logb 2 (ψV v * (mNeg v : ℝ)))
      have hb2 : ⌊Real.logb 2 (ψV v * (mNeg v : ℝ))⌋ = b.2 := by
        have := congrArg Prod.snd hbox
        simpa [boxV] using this
      rw [hb2] at hfl
      have hmNeg_pos : (0 : ℝ) < (mNeg v : ℝ) := Nat.cast_pos.mpr hmb.2.1
      have harg_pos : 0 < ψV v * (mNeg v : ℝ) := mul_pos hψ_pos hmNeg_pos
      have hlog := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) harg_pos).mp (by
        exact_mod_cast hfl)
      rwa [← Real.rpow_intCast (2 : ℝ) (b.2 + 1)]
    have hdiv_tot := div_totient_le_of_primeFactors_subset hv1 hmb.2.1
      (fun p hp ↦ (hR p hp).1) hmb.2.2.1 hmb.2.2.2
    have hμ_eq : μ v = ((v.totient : ℝ) / (v : ℝ)) * ψV v := by
      dsimp only [ψV]
      have hv_ne : (v : ℝ) ≠ 0 := by positivity
      field_simp [hv_ne, htot_pos.ne']
    calc
      μ v = ((v.totient : ℝ) / (v : ℝ)) * ψV v := hμ_eq
      _ ≤ (M₀⁻¹ * ((mNeg v : ℝ) / ((mNeg v).totient : ℝ))) * ψV v :=
            mul_le_mul_of_nonneg_right hdiv_tot hψ_pos.le
      _ = M₀⁻¹ * (ψV v * (mNeg v : ℝ)) / ((mNeg v).totient : ℝ) := by ring
      _ ≤ M₀⁻¹ * (2 : ℝ) ^ (b.2 + 1) / ((mNeg v).totient : ℝ) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2_hi.le (inv_nonneg.mpr hM₀_pos.le))
              hm_tot_pos.le
  let f_inj : ℕ → ℕ × ℕ := fun v ↦ (mPos v, mNeg v)
  have hf_sub : Vf.image f_inj ⊆
      Finset.Ico (2 ^ b.1) (2 ^ (b.1 + 1)) ×ˢ (∏ p ∈ R, p ^ r₀ p).divisors := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv_f, rfl⟩
    have hvV := (Finset.mem_filter.mp (Finset.mem_filter.mp hv_f).1).1
    have hbox := (Finset.mem_filter.mp hv_f).2
    have hmb := hm_bd v hvV
    have hb1 : Nat.log 2 (mPos v) = b.1 := by
      have := congrArg Prod.fst hbox
      simpa [boxV] using this
    have hm_lo : 2 ^ b.1 ≤ mPos v := hb1 ▸ Nat.pow_log_le_self 2 (by have := hmb.1; omega)
    have hm_hi : mPos v < 2 ^ (b.1 + 1) := hb1 ▸ Nat.lt_pow_succ_log_self (by norm_num) (mPos v)
    have hB_ne : ∏ p ∈ R, p ^ r₀ p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hR q hq).1.ne_zero
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hm_lo, hm_hi⟩,
      Nat.mem_divisors.mpr ⟨hmb.2.2.1, hB_ne⟩⟩
  have hf_inj : ∀ v₁ ∈ Vf, ∀ v₂ ∈ Vf, f_inj v₁ = f_inj v₂ → v₁ = v₂ :=
    fun v₁ hv₁ v₂ hv₂ heq ↦ hm_inj v₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1
      v₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1
      (Prod.ext_iff.mp heq).1 (Prod.ext_iff.mp heq).2
  have hsum_div := sum_divisors_inv_totient_le hR r₀
  have hcard_Ico : (Finset.Ico (2 ^ b.1) (2 ^ (b.1 + 1))).card = 2 ^ b.1 := by
    rw [Nat.card_Ico, pow_succ', two_mul, Nat.add_sub_cancel_left]
  calc
    ∑ v ∈ Vf, μ v ≤ ∑ v ∈ Vf, M₀⁻¹ * (2 : ℝ) ^ (b.2 + 1) / ((mNeg v).totient : ℝ) :=
          Finset.sum_le_sum hterm
    _ = M₀⁻¹ * (2 : ℝ) ^ (b.2 + 1) * ∑ v ∈ Vf, ((mNeg v).totient : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = M₀⁻¹ * (2 : ℝ) ^ (b.2 + 1) *
          ∑ q ∈ Vf.image f_inj, (q.2.totient : ℝ)⁻¹ := by
          congr 1; exact (Finset.sum_image (f := fun q : ℕ × ℕ ↦ (q.2.totient : ℝ)⁻¹) hf_inj).symm
    _ ≤ M₀⁻¹ * (2 : ℝ) ^ (b.2 + 1) *
          ∑ q ∈ Finset.Ico (2 ^ b.1) (2 ^ (b.1 + 1)) ×ˢ (∏ p ∈ R, p ^ r₀ p).divisors,
            (q.2.totient : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hf_sub
            fun _ _ _ ↦ by positivity) (by positivity)
    _ = M₀⁻¹ * (2 : ℝ) ^ (b.2 + 1) *
          ((2 : ℝ) ^ b.1 * ∑ d ∈ (∏ p ∈ R, p ^ r₀ p).divisors, (d.totient : ℝ)⁻¹) := by
          congr 1
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, hcard_Ico, nsmul_eq_mul]
          push_cast; rfl
    _ ≤ M₀⁻¹ * (2 : ℝ) ^ (b.2 + 1) * ((2 : ℝ) ^ b.1 * (2 * M₀)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_div (by positivity)) (by positivity)
    _ = 4 * (2 : ℝ) ^ ((b.1 : ℤ) + b.2) := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            zpow_natCast, zpow_one]
          field_simp [hM₀_pos.ne']; ring

/-- **Bilinear dyadic-box edge-weight bound** on a leaf fiber `(V, W, E)`: grouping vertices by
dyadic intervals of `mPos` (or `nPos`) and `ψ * mNeg` (or `ψ * nNeg`) cancels the Euler-totient
loss `M₀` and yields
`∑ e ∈ E, μ e.1 * ν e.2 ≤ 320 * D^(4/5) * (∑ μ)^(3/5) * (∑ ν)^(3/5) * (aL * bL)^(-2/5)`. -/
theorem dyadicBox_bilinear_bound {V W : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hV : ∀ v ∈ V, 1 ≤ v) (hW : ∀ w ∈ W, 1 ≤ w) (hE : E ⊆ V ×ˢ W)
    {μ ν : ℕ → ℝ} (hμ : ∀ v ∈ V, 0 ≤ μ v) (hν : ∀ w ∈ W, 0 ≤ ν w)
    {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 10 ^ 200 ≤ p) (r₀ : ℕ → ℕ)
    {mPos mNeg nPos nNeg : ℕ → ℕ}
    (hm_inj : ∀ v₁ ∈ V, ∀ v₂ ∈ V, mPos v₁ = mPos v₂ → mNeg v₁ = mNeg v₂ → v₁ = v₂)
    (hn_inj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, nPos w₁ = nPos w₂ → nNeg w₁ = nNeg w₂ → w₁ = w₂)
    (hm_bd : ∀ v ∈ V, 1 ≤ mPos v ∧ 1 ≤ mNeg v ∧ mNeg v ∣ ∏ p ∈ R, p ^ r₀ p ∧
      ∀ p ∈ R, 1 ≤ r₀ p → p ∈ v.primeFactors ∪ (mNeg v).primeFactors)
    (hn_bd : ∀ w ∈ W, 1 ≤ nPos w ∧ 1 ≤ nNeg w ∧ nNeg w ∣ ∏ p ∈ R, p ^ r₀ p ∧
      ∀ p ∈ R, 1 ≤ r₀ p → p ∈ w.primeFactors ∪ (nNeg w).primeFactors)
    {aL bL : ℕ} (haL : 1 ≤ aL) (hbL : 1 ≤ bL) {D : ℝ} (hD : 1 / 2 ≤ D)
    (hE_box : ∀ e ∈ E,
      (aL : ℝ) * (mPos e.1 : ℝ) * (((e.2 : ℝ) / (e.2.totient : ℝ) * ν e.2) *
        (nNeg e.2 : ℝ)) ≤ D ∧
      (bL : ℝ) * (((e.1 : ℝ) / (e.1.totient : ℝ) * μ e.1) * (mNeg e.1 : ℝ)) *
        (nPos e.2 : ℝ) ≤ D) :
    ∑ e ∈ E, μ e.1 * ν e.2 ≤
      320 * D ^ (4 / 5 : ℝ) *
        (∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ) *
        ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) := by
  let Vpos : Finset ℕ := V.filter (fun v ↦ 0 < μ v)
  let Wpos : Finset ℕ := W.filter (fun w ↦ 0 < ν w)
  let Epos : Finset (ℕ × ℕ) := E.filter (fun e ↦ 0 < μ e.1 ∧ 0 < ν e.2)
  have hE_eq : ∑ e ∈ E, μ e.1 * ν e.2 = ∑ e ∈ Epos, μ e.1 * ν e.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heVW := Finset.mem_product.mp (hE he)
    by_cases h : 0 < μ e.1 ∧ 0 < ν e.2
    · simp [h]
    · simp only [h, ↓reduceIte]
      rcases not_and_or.mp h with h1 | h2
      · have h0 : μ e.1 = 0 := le_antisymm (not_lt.mp h1) (hμ e.1 heVW.1)
        simp [h0]
      · have h0 : ν e.2 = 0 := le_antisymm (not_lt.mp h2) (hν e.2 heVW.2)
        simp [h0]
  rw [hE_eq]
  have hEpos_sub : Epos ⊆ Vpos ×ˢ Wpos := fun e he ↦ by
    have hf := Finset.mem_filter.mp he
    have hvw := Finset.mem_product.mp (hE hf.1)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hvw.1, hf.2.1⟩,
      Finset.mem_filter.mpr ⟨hvw.2, hf.2.2⟩⟩
  let ψV : ℕ → ℝ := fun v ↦ (v : ℝ) / (v.totient : ℝ) * μ v
  let ψW : ℕ → ℝ := fun w ↦ (w : ℝ) / (w.totient : ℝ) * ν w
  let boxV : ℕ → ℕ × ℤ := fun v ↦ (Nat.log 2 (mPos v), ⌊Real.logb 2 (ψV v * (mNeg v : ℝ))⌋)
  let boxW : ℕ → ℕ × ℤ := fun w ↦ (Nat.log 2 (nPos w), ⌊Real.logb 2 (ψW w * (nNeg w : ℝ))⌋)
  let B_V : Finset (ℕ × ℤ) := Vpos.image boxV
  let B_W : Finset (ℕ × ℤ) := Wpos.image boxW
  let x : ℕ × ℤ → ℝ := fun b ↦ ∑ v ∈ Vpos.filter (fun v ↦ boxV v = b), μ v
  let y : ℕ × ℤ → ℝ := fun c ↦ ∑ w ∈ Wpos.filter (fun w ↦ boxW w = c), ν w
  have hx_nn : ∀ b : ℕ × ℤ, 0 ≤ x b := fun b ↦
    Finset.sum_nonneg fun v hv ↦
      hμ v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  have hy_nn : ∀ c : ℕ × ℤ, 0 ≤ y c := fun c ↦
    Finset.sum_nonneg fun w hw ↦
      hν w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have hx_sum_le : ∑ b ∈ B_V, x b ≤ ∑ v ∈ V, μ v := by
    rw [← Finset.sum_biUnion (by
      intro b₁ _ b₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (by
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        exact h1.symm.trans h2))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun _ _ ↦
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      fun v hv _ ↦ hμ v hv
  have hy_sum_le : ∑ c ∈ B_W, y c ≤ ∑ w ∈ W, ν w := by
    rw [← Finset.sum_biUnion (by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne (by
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        exact h1.symm.trans h2))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun _ _ ↦
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      fun w hw _ ↦ hν w hw
  have hx_bd : ∀ b : ℕ × ℤ, x b ≤ 4 * (2 : ℝ) ^ ((b.1 : ℤ) + b.2) := fun b ↦
    dyadic_fiber_mass_le hV hR r₀ hm_inj hm_bd b
  have hy_bd : ∀ c : ℕ × ℤ, y c ≤ 4 * (2 : ℝ) ^ ((c.1 : ℤ) + c.2) := fun c ↦
    dyadic_fiber_mass_le hW hR r₀ hn_inj hn_bd c
  let A₁ : ℤ := ⌊Real.logb 2 (D / (aL : ℝ))⌋
  let B₁ : ℤ := ⌊Real.logb 2 (D / (bL : ℝ))⌋
  let P_box := (B_V ×ˢ B_W).filter fun bc ↦
    (bc.1.1 : ℤ) + bc.2.2 ≤ A₁ ∧ bc.1.2 + (bc.2.1 : ℤ) ≤ B₁
  have hE_to_P : ∑ e ∈ Epos, μ e.1 * ν e.2 ≤ ∑ bc ∈ P_box, x bc.1 * y bc.2 := by
    have hE_sub : ∑ e ∈ Epos, μ e.1 * ν e.2 ≤
        ∑ bc ∈ P_box, ∑ e ∈ (Vpos.filter (fun v ↦ boxV v = bc.1)) ×ˢ
          (Wpos.filter (fun w ↦ boxW w = bc.2)), μ e.1 * ν e.2 := by
      have hmaps : Epos ⊆ P_box.biUnion fun bc ↦
          (Vpos.filter (fun v ↦ boxV v = bc.1)) ×ˢ (Wpos.filter (fun w ↦ boxW w = bc.2)) := by
        intro e he
        have he_vw := Finset.mem_product.mp (hEpos_sub he)
        have he_E := (Finset.mem_filter.mp he).1
        have he_box := hE_box e he_E
        have he1V := (Finset.mem_filter.mp he_vw.1).1
        have he2W := (Finset.mem_filter.mp he_vw.2).1
        have he1_pos := (Finset.mem_filter.mp he_vw.1).2
        have he2_pos := (Finset.mem_filter.mp he_vw.2).2
        have hmb := hm_bd e.1 he1V
        have hnb := hn_bd e.2 he2W
        have htot1 : (0 : ℝ) < (e.1.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (hV e.1 he1V)
        have htot2 : (0 : ℝ) < (e.2.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (hW e.2 he2W)
        have he1_cast : (0 : ℝ) < (e.1 : ℝ) := Nat.cast_pos.mpr (hV e.1 he1V)
        have he2_cast : (0 : ℝ) < (e.2 : ℝ) := Nat.cast_pos.mpr (hW e.2 he2W)
        have hψ1_pos : 0 < ψV e.1 := mul_pos (div_pos he1_cast htot1) he1_pos
        have hψ2_pos : 0 < ψW e.2 := mul_pos (div_pos he2_cast htot2) he2_pos
        have hmNeg1_pos : (0 : ℝ) < (mNeg e.1 : ℝ) := Nat.cast_pos.mpr hmb.2.1
        have hnNeg2_pos : (0 : ℝ) < (nNeg e.2 : ℝ) := Nat.cast_pos.mpr hnb.2.1
        have h2a : (2 : ℝ) ^ (((boxV e.1).1 : ℤ) + (boxW e.2).2) ≤ D / (aL : ℝ) := by
          have h1 : (2 : ℝ) ^ ((boxV e.1).1 : ℕ) ≤ (mPos e.1 : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by have := hmb.1; omega)
          have h2 : (2 : ℝ) ^ ((boxW e.2).2) ≤ ψW e.2 * (nNeg e.2 : ℝ) := by
            have hfl := Int.floor_le (Real.logb 2 (ψW e.2 * (nNeg e.2 : ℝ)))
            have harg_pos : 0 < ψW e.2 * (nNeg e.2 : ℝ) := mul_pos hψ2_pos hnNeg2_pos
            have hlog := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) harg_pos).mp hfl
            rwa [← Real.rpow_intCast (2 : ℝ) ((boxW e.2).2)]
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
          have hmul : (2 : ℝ) ^ (boxV e.1).1 * (2 : ℝ) ^ (boxW e.2).2 ≤
              (mPos e.1 : ℝ) * (ψW e.2 * (nNeg e.2 : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have hDa : (mPos e.1 : ℝ) * (ψW e.2 * (nNeg e.2 : ℝ)) ≤ D / (aL : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            linarith [he_box.1]
          exact hmul.trans hDa
        have h2b : (2 : ℝ) ^ ((boxV e.1).2 + ((boxW e.2).1 : ℤ)) ≤ D / (bL : ℝ) := by
          have h1 : (2 : ℝ) ^ ((boxV e.1).2) ≤ ψV e.1 * (mNeg e.1 : ℝ) := by
            have hfl := Int.floor_le (Real.logb 2 (ψV e.1 * (mNeg e.1 : ℝ)))
            have harg_pos : 0 < ψV e.1 * (mNeg e.1 : ℝ) := mul_pos hψ1_pos hmNeg1_pos
            have hlog := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) harg_pos).mp hfl
            rwa [← Real.rpow_intCast (2 : ℝ) ((boxV e.1).2)]
          have h2 : (2 : ℝ) ^ ((boxW e.2).1 : ℕ) ≤ (nPos e.2 : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by have := hnb.1; omega)
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
          have hmul : (2 : ℝ) ^ (boxV e.1).2 * (2 : ℝ) ^ (boxW e.2).1 ≤
              (ψV e.1 * (mNeg e.1 : ℝ)) * (nPos e.2 : ℝ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have hDb : (ψV e.1 * (mNeg e.1 : ℝ)) * (nPos e.2 : ℝ) ≤ D / (bL : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            linarith [he_box.2]
          exact hmul.trans hDb
        have hA1 : ((boxV e.1).1 : ℤ) + (boxW e.2).2 ≤ A₁ := by
          refine Int.le_floor.mpr ?_
          rw [← Real.rpow_intCast (2 : ℝ) (((boxV e.1).1 : ℤ) + (boxW e.2).2)] at h2a
          exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr h2a
        have hB1 : (boxV e.1).2 + ((boxW e.2).1 : ℤ) ≤ B₁ := by
          refine Int.le_floor.mpr ?_
          rw [← Real.rpow_intCast (2 : ℝ) ((boxV e.1).2 + ((boxW e.2).1 : ℤ))] at h2b
          exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr h2b
        refine Finset.mem_biUnion.mpr ⟨(boxV e.1, boxW e.2), ?_, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨he_vw.1, rfl⟩, Finset.mem_filter.mpr ⟨he_vw.2, rfl⟩⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ he_vw.1, Finset.mem_image_of_mem _ he_vw.2⟩, hA1, hB1⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hmaps fun e he _ ↦ ?_).trans ?_
      · rcases Finset.mem_biUnion.mp he with ⟨_, _, he_prod⟩
        have he1 := Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_product.mp he_prod).1).1
        have he2 := Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_product.mp he_prod).2).1
        exact mul_nonneg (hμ e.1 he1.1) (hν e.2 he2.1)
      · refine sum_biUnion_le_of_nonneg _ _ _ fun _ _ e he_prod ↦ ?_
        have he1 := Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_product.mp he_prod).1).1
        have he2 := Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_product.mp he_prod).2).1
        exact mul_nonneg (hμ e.1 he1.1) (hν e.2 he2.1)
    refine hE_sub.trans_eq ?_
    refine Finset.sum_congr rfl fun bc _ ↦ ?_
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  let gap : (ℕ × ℤ) × (ℕ × ℤ) → ℕ × ℕ := fun bc ↦
    ((A₁ - ((bc.1.1 : ℤ) + bc.2.2)).toNat, (B₁ - (bc.1.2 + (bc.2.1 : ℤ))).toNat)
  let M : ℕ := P_box.sup (fun bc ↦ (gap bc).1 + (gap bc).2) + 1
  have hP_part : ∑ bc ∈ P_box, x bc.1 * y bc.2 =
      ∑ Δ ∈ Finset.range M ×ˢ Finset.range M,
        ∑ bc ∈ P_box.filter (fun bc ↦ gap bc = Δ), x bc.1 * y bc.2 := by
    refine (Finset.sum_fiberwise_of_maps_to (s := P_box) (t := Finset.range M ×ˢ Finset.range M)
      (g := gap) ?_ (fun bc ↦ x bc.1 * y bc.2)).symm
    intro bc hbc
    have hle : (gap bc).1 + (gap bc).2 ≤ P_box.sup (fun bc ↦ (gap bc).1 + (gap bc).2) :=
      Finset.le_sup (f := fun bc ↦ (gap bc).1 + (gap bc).2) hbc
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  have h2AB : (2 : ℝ) ^ (A₁ + B₁) ≤ D ^ 2 / ((aL : ℝ) * (bL : ℝ)) := by
    have hA1 : (2 : ℝ) ^ A₁ ≤ D / (aL : ℝ) := by
      have hfl := Int.floor_le (Real.logb 2 (D / (aL : ℝ)))
      have hlog := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hfl
      rwa [← Real.rpow_intCast (2 : ℝ) A₁]
    have hB1 : (2 : ℝ) ^ B₁ ≤ D / (bL : ℝ) := by
      have hfl := Int.floor_le (Real.logb 2 (D / (bL : ℝ)))
      have hlog := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hfl
      rwa [← Real.rpow_intCast (2 : ℝ) B₁]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    calc
      (2 : ℝ) ^ A₁ * (2 : ℝ) ^ B₁ ≤ (D / (aL : ℝ)) * (D / (bL : ℝ)) :=
        mul_le_mul hA1 hB1 (by positivity) (by positivity)
      _ = D ^ 2 / ((aL : ℝ) * (bL : ℝ)) := by ring
  have hΔ_bd : ∀ Δ : ℕ × ℕ,
      ∑ bc ∈ P_box.filter (fun bc ↦ gap bc = Δ), x bc.1 * y bc.2 ≤
        4 * D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) *
          ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2) *
          ((∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ)) := by
    intro Δ
    let fΔ : ℕ × ℤ → ℕ × ℤ := fun b ↦
      ((B₁ - (Δ.2 : ℤ) - b.2).toNat, A₁ - (Δ.1 : ℤ) - (b.1 : ℤ))
    let B_sub := B_V.filter (fun b ↦ fΔ b ∈ B_W ∧ 0 ≤ B₁ - (Δ.2 : ℤ) - b.2)
    have hf_inj : ∀ b₁ ∈ B_sub, ∀ b₂ ∈ B_sub, fΔ b₁ = fΔ b₂ → b₁ = b₂ := by
      intro b₁ hb₁ b₂ hb₂ heq
      have hnn1 : 0 ≤ B₁ - (Δ.2 : ℤ) - b₁.2 := (Finset.mem_filter.mp hb₁).2.2
      have hnn2 : 0 ≤ B₁ - (Δ.2 : ℤ) - b₂.2 := (Finset.mem_filter.mp hb₂).2.2
      have hfst : (B₁ - (Δ.2 : ℤ) - b₁.2).toNat = (B₁ - (Δ.2 : ℤ) - b₂.2).toNat :=
        (Prod.ext_iff.mp heq).1
      have hsnd : A₁ - (Δ.1 : ℤ) - (b₁.1 : ℤ) = A₁ - (Δ.1 : ℤ) - (b₂.1 : ℤ) :=
        (Prod.ext_iff.mp heq).2
      ext <;> omega
    have hmap : P_box.filter (fun bc ↦ gap bc = Δ) ⊆
        B_sub.image (fun b ↦ (b, fΔ b)) := by
      intro bc hbc
      have hP := (Finset.mem_filter.mp hbc).1
      have hgap := (Finset.mem_filter.mp hbc).2
      have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hP).1
      have hcond := (Finset.mem_filter.mp hP).2
      have h1 : (A₁ - ((bc.1.1 : ℤ) + bc.2.2)).toNat = Δ.1 := (Prod.ext_iff.mp hgap).1
      have h2 : (B₁ - (bc.1.2 + (bc.2.1 : ℤ))).toNat = Δ.2 := (Prod.ext_iff.mp hgap).2
      have hbc2 : bc.2 = fΔ bc.1 := by
        ext
        · dsimp only [fΔ]; omega
        · dsimp only [fΔ]; omega
      refine Finset.mem_image.mpr ⟨bc.1, Finset.mem_filter.mpr ⟨hprod.1, ?_, ?_⟩, ?_⟩
      · rw [← hbc2]; exact hprod.2
      · omega
      · exact Prod.ext rfl hbc2.symm
    have hsum_img : ∑ bc ∈ P_box.filter (fun bc ↦ gap bc = Δ), x bc.1 * y bc.2 ≤
        ∑ b ∈ B_sub, x b * y (fΔ b) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hmap
        fun bc _ _ ↦ mul_nonneg (hx_nn bc.1) (hy_nn bc.2)
      refine h1.trans_eq ?_
      exact Finset.sum_image fun b₁ _ b₂ _ h ↦ (Prod.ext_iff.mp h).1
    have hterm_bd : ∀ b ∈ B_sub,
        x b * y (fΔ b) ≤
          (16 * (D ^ 2 / ((aL : ℝ) * (bL : ℝ))) * (2 : ℝ) ^ (-((Δ.1 + Δ.2 : ℕ) : ℤ))) ^
            (2 / 5 : ℝ) * (x b * y (fΔ b)) ^ (3 / 5 : ℝ) := by
      intro b hb
      have hb_nn : 0 ≤ B₁ - (Δ.2 : ℤ) - b.2 := (Finset.mem_filter.mp hb).2.2
      have hsum_exp : (b.1 : ℤ) + b.2 + (((fΔ b).1 : ℤ) + (fΔ b).2) =
          A₁ + B₁ - ((Δ.1 + Δ.2 : ℕ) : ℤ) := by
        dsimp only [fΔ]; push_cast; omega
      have hxy_le : x b * y (fΔ b) ≤
          16 * (D ^ 2 / ((aL : ℝ) * (bL : ℝ))) * (2 : ℝ) ^ (-((Δ.1 + Δ.2 : ℕ) : ℤ)) := by
        calc
          x b * y (fΔ b)
              ≤ (4 * (2 : ℝ) ^ ((b.1 : ℤ) + b.2)) *
                  (4 * (2 : ℝ) ^ (((fΔ b).1 : ℤ) + (fΔ b).2)) :=
                mul_le_mul (hx_bd b) (hy_bd (fΔ b)) (hy_nn _) (by positivity)
          _ = 16 * ((2 : ℝ) ^ ((b.1 : ℤ) + b.2) * (2 : ℝ) ^ (((fΔ b).1 : ℤ) + (fΔ b).2)) := by
                ring
          _ = 16 * (2 : ℝ) ^ ((b.1 : ℤ) + b.2 + (((fΔ b).1 : ℤ) + (fΔ b).2)) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          _ = 16 * (2 : ℝ) ^ (A₁ + B₁ - ((Δ.1 + Δ.2 : ℕ) : ℤ)) := by rw [hsum_exp]
          _ = 16 * (2 : ℝ) ^ (A₁ + B₁) * (2 : ℝ) ^ (-((Δ.1 + Δ.2 : ℕ) : ℤ)) := by
                rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
          _ ≤ 16 * (D ^ 2 / ((aL : ℝ) * (bL : ℝ))) * (2 : ℝ) ^ (-((Δ.1 + Δ.2 : ℕ) : ℤ)) := by
                gcongr
      have hxy_nn : 0 ≤ x b * y (fΔ b) := mul_nonneg (hx_nn b) (hy_nn (fΔ b))
      have h25 := Real.rpow_le_rpow hxy_nn hxy_le (by norm_num : (0 : ℝ) ≤ 2 / 5)
      have hsplit : x b * y (fΔ b) =
          (x b * y (fΔ b)) ^ (2 / 5 : ℝ) * (x b * y (fΔ b)) ^ (3 / 5 : ℝ) := by
        rcases hxy_nn.eq_or_lt with h0 | hpos
        · rw [← h0]; norm_num
        · rw [← Real.rpow_add hpos]; norm_num
      conv_lhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_right h25 (Real.rpow_nonneg hxy_nn _)
    have hcoeff_bd :
        (16 * (D ^ 2 / ((aL : ℝ) * (bL : ℝ))) * (2 : ℝ) ^ (-((Δ.1 + Δ.2 : ℕ) : ℤ))) ^
          (2 / 5 : ℝ) ≤
          4 * D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) *
            ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2) := by
      have hD_nn : 0 ≤ D := by linarith
      have hab_pos : 0 < (aL : ℝ) * (bL : ℝ) := by positivity
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity)]
      have h16 : (16 : ℝ) ^ (2 / 5 : ℝ) ≤ 4 := by
        have hpow : (16 : ℝ) ^ (2 : ℕ) ≤ (4 : ℝ) ^ (5 : ℕ) := by norm_num
        have h16_eq : (16 : ℝ) ^ (2 / 5 : ℝ) = ((16 : ℝ) ^ (2 : ℕ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have h4_eq : (4 : ℝ) = ((4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h16_eq, h4_eq]
        exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hD2 : (D ^ 2 / ((aL : ℝ) * (bL : ℝ))) ^ (2 / 5 : ℝ) =
          D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (pow_nonneg hD_nn 2) (inv_nonneg.mpr hab_pos.le),
          ← Real.rpow_natCast D 2, ← Real.rpow_mul hD_nn,
          Real.inv_rpow hab_pos.le, ← Real.rpow_neg hab_pos.le]
        norm_num
      have h2Δ : ((2 : ℝ) ^ (-((Δ.1 + Δ.2 : ℕ) : ℤ))) ^ (2 / 5 : ℝ) =
          ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2) := by
        rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 / 5 : ℝ))) (Δ.1 + Δ.2),
          ← Real.rpow_mul (by norm_num)]
        push_cast; ring_nf
      rw [hD2, h2Δ]
      calc
        (16 : ℝ) ^ (2 / 5 : ℝ) * (D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ))) *
            ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2)
            ≤ 4 * (D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ))) *
                ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h16 (by positivity)) (by positivity)
        _ = 4 * D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) *
              ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2) := by ring
    have h35 : ∑ b ∈ B_sub, (x b * y (fΔ b)) ^ (3 / 5 : ℝ) ≤
        (∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ) := by
      have h0 := sum_rpow_three_fifths_mul_le B_sub
        (fun b _ ↦ hx_nn b) (fun b _ ↦ hy_nn (fΔ b))
      have hx_le : ∑ b ∈ B_sub, x b ≤ ∑ v ∈ V, μ v :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun b _ _ ↦ hx_nn b).trans hx_sum_le
      have hy_le : ∑ b ∈ B_sub, y (fΔ b) ≤ ∑ w ∈ W, ν w := by
        rw [← Finset.sum_image (f := y) hf_inj]
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ ↦ hy_nn c).trans hy_sum_le
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
        exact (Finset.mem_filter.mp hb).2.1
      have hV_nn : 0 ≤ ∑ v ∈ V, μ v := Finset.sum_nonneg hμ
      exact h0.trans (mul_le_mul
        (Real.rpow_le_rpow (Finset.sum_nonneg fun b _ ↦ hx_nn b) hx_le (by norm_num))
        (Real.rpow_le_rpow (Finset.sum_nonneg fun b _ ↦ hy_nn (fΔ b)) hy_le (by norm_num))
        (Real.rpow_nonneg (Finset.sum_nonneg fun b _ ↦ hy_nn (fΔ b)) _)
        (Real.rpow_nonneg hV_nn _))
    calc
      ∑ bc ∈ P_box.filter (fun bc ↦ gap bc = Δ), x bc.1 * y bc.2
          ≤ ∑ b ∈ B_sub, x b * y (fΔ b) := hsum_img
      _ ≤ ∑ b ∈ B_sub,
            (16 * (D ^ 2 / ((aL : ℝ) * (bL : ℝ))) * (2 : ℝ) ^ (-((Δ.1 + Δ.2 : ℕ) : ℤ))) ^
              (2 / 5 : ℝ) * (x b * y (fΔ b)) ^ (3 / 5 : ℝ) := Finset.sum_le_sum hterm_bd
      _ = (16 * (D ^ 2 / ((aL : ℝ) * (bL : ℝ))) * (2 : ℝ) ^ (-((Δ.1 + Δ.2 : ℕ) : ℤ))) ^
            (2 / 5 : ℝ) * ∑ b ∈ B_sub, (x b * y (fΔ b)) ^ (3 / 5 : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ (4 * D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) *
            ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2)) *
            ((∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ)) :=
            mul_le_mul hcoeff_bd h35 (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (mul_nonneg (hx_nn _) (hy_nn _)) _) (by positivity)
  have hgeom25 : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ k ≤ 5 := by
    let r : ℝ := (2 : ℝ) ^ (-(2 / 5 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt : r < 4 / 5 := by
      have h45 : ((5 / 4 : ℝ) ^ (5 : ℕ)) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have hpow45 := Real.rpow_lt_rpow (by positivity) h45 (by norm_num : (0 : ℝ) < 1 / 5)
      have hl : ((5 / 4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 5 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hr' : ((2 : ℝ) ^ (2 : ℕ)) ^ (1 / 5 : ℝ) = (2 : ℝ) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hl, hr'] at hpow45
      dsimp only [r]
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 4 / 5) (by linarith)
    rw [geom_sum_eq (by linarith : r ≠ 1)]
    have h1 : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      have hne' : 1 - r ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    rw [h1]
    have hnum : 1 - r ^ M ≤ 1 := by linarith [pow_nonneg hr_pos.le M]
    have hden : (1 / 5 : ℝ) ≤ 1 - r := by linarith
    calc
      (1 - r ^ M) / (1 - r) ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ 1 / (1 / 5) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
      _ = 5 := by norm_num
  have hdouble_geom :
      ∑ Δ ∈ Finset.range M ×ˢ Finset.range M, ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2) ≤ 25 := by
    simp_rw [pow_add]
    rw [Finset.sum_product]
    calc
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ a * ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ b
          = (∑ a ∈ Finset.range M, ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ a) *
              (∑ b ∈ Finset.range M, ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ b) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ 5 * 5 :=
          mul_le_mul hgeom25 hgeom25 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
      _ = 25 := by norm_num
  have hV_nn : 0 ≤ ∑ v ∈ V, μ v := Finset.sum_nonneg hμ
  have hW_nn : 0 ≤ ∑ w ∈ W, ν w := Finset.sum_nonneg hν
  let Cbox : ℝ := 4 * D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) *
    ((∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ))
  have hCbox_nn : 0 ≤ Cbox := by positivity
  calc
    ∑ e ∈ Epos, μ e.1 * ν e.2
        ≤ ∑ bc ∈ P_box, x bc.1 * y bc.2 := hE_to_P
    _ = ∑ Δ ∈ Finset.range M ×ˢ Finset.range M,
          ∑ bc ∈ P_box.filter (fun bc ↦ gap bc = Δ), x bc.1 * y bc.2 := hP_part
    _ ≤ ∑ Δ ∈ Finset.range M ×ˢ Finset.range M,
          Cbox * ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2) := by
          refine Finset.sum_le_sum fun Δ _ ↦ ?_
          refine (hΔ_bd Δ).trans_eq ?_
          dsimp only [Cbox]; ring
    _ = Cbox * ∑ Δ ∈ Finset.range M ×ˢ Finset.range M,
          ((2 : ℝ) ^ (-(2 / 5 : ℝ))) ^ (Δ.1 + Δ.2) := by rw [← Finset.mul_sum]
    _ ≤ Cbox * 25 := mul_le_mul_of_nonneg_left hdouble_geom hCbox_nn
    _ ≤ 320 * D ^ (4 / 5 : ℝ) *
          (∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ) *
          ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) := by
          calc Cbox * 25
              = 100 * (D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) *
                  ((∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ))) := by
                dsimp only [Cbox]; ring
            _ ≤ 320 * (D ^ (4 / 5 : ℝ) * ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) *
                  ((∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 320 * D ^ (4 / 5 : ℝ) *
                  (∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ) *
                  ((aL : ℝ) * (bL : ℝ)) ^ (-(2 / 5 : ℝ)) := by ring

end DyadicBoxBounds

/-! ### Section 3: Non-Degenerate Witnesses -/

section Witnesses

example : ∑ p ∈ ({3, 5} : Finset ℕ), (p : ℝ) ^ (-(6 / 5 : ℝ)) ≤
    8 * (2 : ℝ) ^ (-(1 / 5 : ℝ)) :=
  sum_rpow_neg_six_fifths_le {3, 5} (by norm_num) fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num

example : ∑ _e ∈ ({(2, 2)} : Finset (ℕ × ℕ)), (1 : ℝ) * (1 : ℝ) ≤
    320 * (6 : ℝ) ^ (4 / 5 : ℝ) *
      (∑ _v ∈ ({2, 3} : Finset ℕ), (1 : ℝ)) ^ (3 / 5 : ℝ) *
      ((∑ _w ∈ ({2, 3} : Finset ℕ), (1 : ℝ)) ^ (3 / 5 : ℝ)) *
      (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ^ (-(2 / 5 : ℝ)) := by
  refine dyadicBox_bilinear_bound (V := {2, 3}) (W := {2, 3}) (E := {(2, 2)})
    (by decide) (by decide) (by decide) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
    (R := ∅) (fun _ hp ↦ (Finset.notMem_empty _ hp).elim) (fun _ ↦ 0)
    (mPos := id) (mNeg := fun _ ↦ 1) (nPos := id) (nNeg := fun _ ↦ 1)
    (fun _ _ _ _ h _ ↦ h) (fun _ _ _ _ h _ ↦ h)
    (fun v hv ↦ ⟨by
        rcases Finset.mem_insert.mp hv with rfl | hv
        · norm_num
        · rw [Finset.mem_singleton.mp hv]; norm_num,
      le_rfl, one_dvd _, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩)
    (fun w hw ↦ ⟨by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · norm_num
        · rw [Finset.mem_singleton.mp hw]; norm_num,
      le_rfl, one_dvd _, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩)
    (D := 6) le_rfl le_rfl (by norm_num) fun e he ↦ ?_
  rw [Finset.mem_singleton] at he; subst he
  norm_num [Nat.totient_two]

end Witnesses

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
