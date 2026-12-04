module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanDouble

import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanOrder
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanJacobi
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanWeight
import Mathlib.Data.Nat.ModEq

/-!
# Three-Range Prime-Square Sieve for Soundararajan Case 2

This module proves `card_T_good_lower_bound`, bounding from below the number of good triples
`(n, t, m)` with `Squarefree ((n ^ g₀ - m ^ 2) / t ^ 2)` via a five-piece decomposition of
non-squarefree bad triples across small (`11 ≤ p ≤ S₀`), medium (`S₀ < p ≤ Y`), and large
(`p > Y`) primes.
-/

public section

open scoped BigOperators

namespace TauCeti.SoundararajanOrder

/-! ### Part 4: Helper Definitions and Basic Properties -/

private abbrev sieveNSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc N (2 * N)).filter (fun n ↦ Squarefree n ∧ n % 420 = 1)

private abbrev sieveTSet (T : ℕ) : Finset ℕ :=
  (Finset.Icc T (T + T / 8)).filter (fun t ↦ Squarefree t ∧ t % 210 = 1)

private abbrev sieveTAll (g₀ N T M : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((sieveNSet N ×ˢ sieveTSet T) ×ˢ Finset.Icc 1 M).filter fun x : (ℕ × ℕ) × ℕ ↦
    Nat.Coprime x.1.1 x.1.2 ∧ 210 ∣ x.2 ∧ x.1.2 ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2

private abbrev sieveTGood (g₀ N T M : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((sieveNSet N ×ˢ sieveTSet T) ×ˢ Finset.Icc 1 M).filter fun x : (ℕ × ℕ) × ℕ ↦
    Nat.Coprime x.1.1 x.1.2 ∧ 210 ∣ x.2 ∧ x.1.2 ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2 ∧
    Squarefree ((x.1.1 ^ g₀ - x.2 ^ 2) / x.1.2 ^ 2)

private abbrev sieveB1a (g₀ N T M S₀ : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
    ∃ p ∈ (Finset.Icc 11 S₀).filter Nat.Prime,
      ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2

private abbrev sieveB1b (g₀ N T M S₀ : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
    ∃ p ∈ x.1.1.primeFactors, p ≤ S₀ ∧ p ∣ x.2

private abbrev sieveB2a (g₀ N T M S₀ : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
    ∃ p ∈ x.1.1.primeFactors, S₀ < p ∧ p ∣ x.2

private abbrev sieveB2b (g₀ N T M S₀ Y : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
    ∃ p ∈ (Finset.Ioc S₀ Y).filter Nat.Prime,
      ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2

private abbrev sieveB3 (g₀ N T M Y : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
    Nat.Coprime x.2 x.1.1 ∧
    ∃ p ∈ (x.1.1 ^ g₀ - x.2 ^ 2).primeFactors, Y < p ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2

private noncomputable def sieveW (g₀ N T : ℕ) : ℝ :=
  ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
    if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0

private noncomputable def sievePV (N T A₀ : ℕ) (Dmax : ℝ) : ℝ :=
  3 * (A₀ : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Real.sqrt ((2 * N : ℕ) : ℝ) *
    (1 + Real.log ((2 * N : ℕ) : ℝ)) +
    2 * ((2 * N : ℕ) : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Dmax / (A₀ : ℝ)

private noncomputable def sieveMT (T M : ℕ) : ℝ := (M : ℝ) / (210 * (T : ℝ) ^ 2)

private lemma sieveT_odd {T t : ℕ} (ht : t ∈ sieveTSet T) : Odd t :=
  Nat.odd_iff.mpr (Nat.ModEq.of_dvd (by norm_num : 2 ∣ 210)
    ((Finset.mem_filter.mp ht).2.2.trans (by norm_num : 1 = 1 % 210)))

private lemma sieveT_sf {T t : ℕ} (ht : t ∈ sieveTSet T) : Squarefree t :=
  (Finset.mem_filter.mp ht).2.1

private lemma sieveT_cop210 {T t : ℕ} (ht : t ∈ sieveTSet T) : Nat.Coprime 210 t := by
  have hm := (Finset.mem_filter.mp ht).2.2
  rw [Nat.Coprime, Nat.gcd_rec, hm]; norm_num

private lemma sieve_m_sq_lt_ng {g₀ N M n m : ℕ} (hM1 : 1 ≤ M) (hM_sq : 4 * M ^ 2 ≤ N ^ g₀)
    (hn : n ∈ sieveNSet N) (hm : m ∈ Finset.Icc 1 M) : m ^ 2 < n ^ g₀ := by
  have hnN : N ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  have h1 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hmM 2
  have h2 : N ^ g₀ ≤ n ^ g₀ := Nat.pow_le_pow_left hnN g₀
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1
  omega

private lemma sieveW_nonneg (g₀ N T : ℕ) : 0 ≤ sieveW g₀ N T :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma sievePV_nonneg {N T A₀ : ℕ} {Dmax : ℝ} (hN3 : 3 ≤ N) (hDmax_nn : 0 ≤ Dmax) :
    0 ≤ sievePV N T A₀ Dmax := by
  unfold sievePV
  have hlog : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  positivity

private lemma sieveMT_nonneg (T M : ℕ) : 0 ≤ sieveMT T M := by
  unfold sieveMT; positivity

private lemma sieve_dvd_to_mod {g₀ N T M p : ℕ} {x : (ℕ × ℕ) × ℕ}
    (hT1 : 1 ≤ T) (hM1 : 1 ≤ M) (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hp1 : 1 ≤ p)
    (hxP : x ∈ (sieveNSet N ×ˢ sieveTSet T) ×ˢ Finset.Icc 1 M)
    (hdvd : (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2) :
    x.2 ^ 2 % (p * x.1.2) ^ 2 = x.1.1 ^ g₀ % (p * x.1.2) ^ 2 := by
  have hn_m := (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).1
  have ht_m := (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).2
  have hm_m := (Finset.mem_product.mp hxP).2
  have ht1 : 1 ≤ x.1.2 := hT1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_m).1).1
  have hlt := (sieve_m_sq_lt_ng hM1 hM_sq hn_m hm_m).le
  exact (dvd_sub_iff_mod_eq hlt (Nat.one_le_pow 2 _ (Nat.mul_pos hp1 ht1))).mp hdvd

/-! ### Part 4a: Lower Bound on `#T_all` and Five-Piece Cover -/

private lemma card_sieveTAll_lower {g₀ N T M : ℕ}
    (hT1 : 1 ≤ T) (hM1 : 1 ≤ M) (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) :
    ((64 : ℝ) / 81) * sieveMT T M * sieveW g₀ N T - sieveW g₀ N T ≤
      ((sieveTAll g₀ N T M).card : ℝ) := by
  have hTall_sum : ((sieveTAll g₀ N T M).card : ℝ) =
      ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
        if Nat.Coprime n t then
          (((Finset.Icc 1 M).filter
            (fun m ↦ 210 ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ)
        else 0 := by
    have hcard_eq : (sieveTAll g₀ N T M).card =
        ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
          if Nat.Coprime n t then
            ((Finset.Icc 1 M).filter
              (fun m ↦ 210 ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card
          else 0 := by
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun t ht ↦ ?_
      have ht1 : 1 ≤ t := hT1.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      by_cases hcop : Nat.Coprime n t
      · rw [ite_eq_left hcop, Finset.card_filter]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hle := (sieve_m_sq_lt_ng hM1 hM_sq hn hm).le
        have hdvd := dvd_sub_iff_mod_eq hle (Nat.one_le_pow 2 t ht1)
        refine if_congr ?_ rfl rfl
        exact ⟨fun h ↦ ⟨h.2.1, hdvd.mp h.2.2⟩, fun h ↦ ⟨hcop, h.1, hdvd.mpr h.2⟩⟩
      · rw [ite_eq_right hcop]
        exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hcop h.1
    exact_mod_cast hcard_eq
  rw [hTall_sum]
  have hterm : ∀ n ∈ sieveNSet N, ∀ t ∈ sieveTSet T,
      (((64 : ℝ) / 81) * sieveMT T M - 1) *
        (if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0) ≤
      if Nat.Coprime n t then
        (((Finset.Icc 1 M).filter
          (fun m ↦ 210 ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ)
      else 0 := by
    intro n _ t ht
    by_cases hcop : Nat.Coprime n t
    · rw [ite_eq_left hcop, ite_eq_left hcop]
      have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
      have ht1 : 1 ≤ t := hT1.trans htIcc.1
      have hlo_nat :=
        (card_Icc_mul_sqRoots_bounds (by omega) ht1 (sieveT_cop210 ht) M (a := n ^ g₀)).1
      have hloR : ((sqRootsModSq (n ^ g₀) t).card : ℝ) * (((M / (210 * t ^ 2) : ℕ) : ℝ)) ≤
          (((Finset.Icc 1 M).filter
            (fun m ↦ 210 ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ) := by
        exact_mod_cast hlo_nat
      refine le_trans ?_ hloR
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hdiv : (M : ℝ) / (210 * (t : ℝ) ^ 2) - 1 ≤ ((M / (210 * t ^ 2) : ℕ) : ℝ) := by
        have hqpos : 1 ≤ 210 * t ^ 2 := by nlinarith
        have hlt : M < (M / (210 * t ^ 2) + 1) * (210 * t ^ 2) := by
          have h1 := Nat.div_add_mod M (210 * t ^ 2)
          have h2 := Nat.mod_lt M hqpos
          nlinarith
        have hltR : (M : ℝ) < (((M / (210 * t ^ 2) : ℕ) : ℝ) + 1) * (210 * (t : ℝ) ^ 2) := by
          exact_mod_cast hlt
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 210 * (t : ℝ) ^ 2)).mpr hltR]
      have ht_hi : (t : ℝ) ≤ (9 : ℝ) / 8 * (T : ℝ) := by
        have h1 : t ≤ T + T / 8 := htIcc.2
        have h2 : 8 * (T / 8) ≤ T := Nat.mul_div_le T 8
        have h3 : 8 * t ≤ 9 * T := by omega
        have h3R : (8 : ℝ) * (t : ℝ) ≤ 9 * (T : ℝ) := by exact_mod_cast h3
        linarith
      have ht2_hi : (t : ℝ) ^ 2 ≤ ((81 : ℝ) / 64) * (T : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_hi 2
        linarith [show ((9 : ℝ) / 8 * (T : ℝ)) ^ 2 = (81 : ℝ) / 64 * (T : ℝ) ^ 2 by ring]
      have hfrac : ((64 : ℝ) / 81) * sieveMT T M ≤ (M : ℝ) / (210 * (t : ℝ) ^ 2) := by
        unfold sieveMT
        rw [show (64 : ℝ) / 81 * ((M : ℝ) / (210 * (T : ℝ) ^ 2)) =
          (M : ℝ) / (210 * ((81 : ℝ) / 64 * (T : ℝ) ^ 2)) by ring]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity)
          (mul_le_mul_of_nonneg_left ht2_hi (by norm_num))
      linarith
    · rw [ite_eq_right hcop, ite_eq_right hcop, mul_zero]
  calc ((64 : ℝ) / 81) * sieveMT T M * sieveW g₀ N T - sieveW g₀ N T
      = (((64 : ℝ) / 81) * sieveMT T M - 1) * sieveW g₀ N T := by ring
    _ = ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T, (((64 : ℝ) / 81) * sieveMT T M - 1) *
          (if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0) := by
        unfold sieveW; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun t ht ↦ hterm n hn t ht

private lemma card_sieveTAll_le_cover {g₀ N T M S₀ Y : ℕ}
    (hg₀3 : 3 ≤ g₀) (hM1 : 1 ≤ M) (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) :
    ((sieveTAll g₀ N T M).card : ℝ) ≤
      ((sieveTGood g₀ N T M).card : ℝ) + ((sieveB1a g₀ N T M S₀).card : ℝ) +
      ((sieveB1b g₀ N T M S₀).card : ℝ) + ((sieveB2a g₀ N T M S₀).card : ℝ) +
      ((sieveB2b g₀ N T M S₀ Y).card : ℝ) + ((sieveB3 g₀ N T M Y).card : ℝ) := by
  have hcover : sieveTAll g₀ N T M ⊆ sieveTGood g₀ N T M ∪
      (sieveB1a g₀ N T M S₀ ∪ sieveB1b g₀ N T M S₀ ∪ sieveB2a g₀ N T M S₀ ∪
        sieveB2b g₀ N T M S₀ Y ∪ sieveB3 g₀ N T M Y) := by
    intro x hx
    simp only [Finset.mem_union]
    by_cases hsf : Squarefree ((x.1.1 ^ g₀ - x.2 ^ 2) / x.1.2 ^ 2)
    · left
      simp only [sieveTAll, sieveTGood, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hsf⟩
    · right
      have hx' := Finset.mem_filter.mp hx
      have hn_mem := (Finset.mem_product.mp (Finset.mem_product.mp hx'.1).1).1
      have hm_mem := (Finset.mem_product.mp hx'.1).2
      have h210m := hx'.2.2.1
      have ht2_dvd := hx'.2.2.2
      have hlt_ng := sieve_m_sq_lt_ng hM1 hM_sq hn_mem hm_mem
      by_cases hcop_mn : Nat.Coprime x.2 x.1.1
      · rw [Nat.squarefree_iff_prime_squarefree] at hsf; push Not at hsf
        obtain ⟨p, hp, hpp⟩ := hsf
        have hp2_d0 : p ^ 2 ∣ (x.1.1 ^ g₀ - x.2 ^ 2) / x.1.2 ^ 2 := by simpa [sq] using hpp
        have hpt2 : (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2 := by
          rw [mul_pow, ← Nat.mul_div_cancel' ht2_dvd, mul_comm (p ^ 2)]
          exact mul_dvd_mul_left (x.1.2 ^ 2) hp2_d0
        have hp_sub : p ∣ x.1.1 ^ g₀ - x.2 ^ 2 :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self p two_ne_zero) _)
            (by simpa [mul_pow] using hpt2)
        have hp11 : 11 ≤ p := by
          by_contra hlt
          have hp210 : p ∣ 210 := by
            have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
              have hp2 := hp.two_le
              interval_cases p <;> first | exact absurd hp (by decide) | omega
            rcases this with rfl | rfl | rfl | rfl <;> norm_num
          have hpm : p ∣ x.2 := dvd_trans hp210 h210m
          have hpng : p ∣ x.1.1 ^ g₀ := by
            have heq : x.1.1 ^ g₀ = x.2 ^ 2 + (x.1.1 ^ g₀ - x.2 ^ 2) := by omega
            rw [heq]; exact dvd_add (dvd_pow hpm two_ne_zero) hp_sub
          have hpn : p ∣ x.1.1 := hp.dvd_of_dvd_pow hpng
          have := prime_ge_11_of_mod_eq_one (Or.inl rfl) (Finset.mem_filter.mp hn_mem).2.2 hp hpn
          omega
        have hp_not_n : ¬ (p ∣ x.1.1) := by
          intro hpn
          have hpm2 : p ∣ x.2 ^ 2 := by
            have heq : x.2 ^ 2 = x.1.1 ^ g₀ - (x.1.1 ^ g₀ - x.2 ^ 2) := by omega
            rw [heq]; exact Nat.dvd_sub (dvd_pow hpn (by omega)) hp_sub
          exact hp.not_dvd_one
            (hcop_mn.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpm2) hpn)
        by_cases hleS : p ≤ S₀
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr
            ⟨hx, p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp11, hleS⟩, hp⟩, hp_not_n, hpt2⟩))))
        · by_cases hleY : p ≤ Y
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr
              ⟨hx, p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hleY⟩, hp⟩,
                hp_not_n, hpt2⟩))
          · have hp_pf : p ∈ (x.1.1 ^ g₀ - x.2 ^ 2).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hp, hp_sub, by omega⟩
            exact Or.inr (Finset.mem_filter.mpr ⟨hx, hcop_mn, p, hp_pf, by omega, hpt2⟩)
      · have hg_ne1 : Nat.gcd x.2 x.1.1 ≠ 1 := hcop_mn
        obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg_ne1
        have hqm : q ∣ x.2 := dvd_trans hqg (Nat.gcd_dvd_left _ _)
        have hqn : q ∣ x.1.1 := dvd_trans hqg (Nat.gcd_dvd_right _ _)
        have hn0 : x.1.1 ≠ 0 := (Finset.mem_filter.mp hn_mem).2.1.ne_zero
        have hq_pf : q ∈ x.1.1.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
        by_cases hleS : q ≤ S₀
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr
            ⟨hx, q, hq_pf, hleS, hqm⟩))))
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr
            ⟨hx, q, hq_pf, by omega, hqm⟩)))
  have h1 : (sieveTAll g₀ N T M).card ≤ (sieveTGood g₀ N T M).card +
      (sieveB1a g₀ N T M S₀).card + (sieveB1b g₀ N T M S₀).card +
      (sieveB2a g₀ N T M S₀).card + (sieveB2b g₀ N T M S₀ Y).card +
      (sieveB3 g₀ N T M Y).card := by
    have hu := Finset.card_le_card hcover
    have u1 := Finset.card_union_le (sieveTGood g₀ N T M)
      (sieveB1a g₀ N T M S₀ ∪ sieveB1b g₀ N T M S₀ ∪ sieveB2a g₀ N T M S₀ ∪
        sieveB2b g₀ N T M S₀ Y ∪ sieveB3 g₀ N T M Y)
    have u2 := Finset.card_union_le (sieveB1a g₀ N T M S₀ ∪ sieveB1b g₀ N T M S₀ ∪
      sieveB2a g₀ N T M S₀ ∪ sieveB2b g₀ N T M S₀ Y) (sieveB3 g₀ N T M Y)
    have u3 := Finset.card_union_le (sieveB1a g₀ N T M S₀ ∪ sieveB1b g₀ N T M S₀ ∪
      sieveB2a g₀ N T M S₀) (sieveB2b g₀ N T M S₀ Y)
    have u4 := Finset.card_union_le (sieveB1a g₀ N T M S₀ ∪ sieveB1b g₀ N T M S₀)
      (sieveB2a g₀ N T M S₀)
    have u5 := Finset.card_union_le (sieveB1a g₀ N T M S₀) (sieveB1b g₀ N T M S₀)
    omega
  exact_mod_cast h1

/-! ### Part 4b: Upper Bounds on the Five Bad Sets -/

private lemma card_sieveB1a_upper {g₀ N T M S₀ : ℕ}
    (hT1 : 1 ≤ T) (hM1 : 1 ≤ M) (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hS₀ : 10 ≤ S₀) :
    ((sieveB1a g₀ N T M S₀).card : ℝ) ≤
      ((1 : ℝ) / 5) * sieveMT T M * sieveW g₀ N T + 2 * (S₀ : ℝ) * sieveW g₀ N T := by
  let P_sm := (Finset.Icc 11 S₀).filter Nat.Prime
  have hsub : sieveB1a g₀ N T M S₀ ⊆ P_sm.biUnion (fun p ↦ (sieveTAll g₀ N T M).filter
      fun x : (ℕ × ℕ) × ℕ ↦ ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2) := by
    intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxA, p, hp, hpn, hpt2⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hxA, hpn, hpt2⟩⟩
  have h1 : ((sieveB1a g₀ N T M S₀).card : ℝ) ≤ ∑ p ∈ P_sm,
      (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm_p : ∀ p ∈ P_sm,
      (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card : ℝ) ≤
      (2 * sieveMT T M / ((p : ℝ) ^ 2) + 2) * sieveW g₀ N T := by
    intro p hp_mem
    have hp' := Finset.mem_filter.mp hp_mem
    have hp11 : 11 ≤ p := (Finset.mem_Icc.mp hp'.1).1
    have hp := hp'.2
    have hfib : ((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card ≤
        ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
          if Nat.Coprime n t then
            if ¬ (p ∣ n) then
              ((Finset.Icc 1 M).filter
                (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card
            else 0
          else 0 := by
      have hsub_all : (sieveTAll g₀ N T M).filter (fun x : (ℕ × ℕ) × ℕ ↦
          ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2) ⊆
          ((sieveNSet N ×ˢ sieveTSet T) ×ˢ Finset.Icc 1 M).filter fun x : (ℕ × ℕ) × ℕ ↦
            Nat.Coprime x.1.1 x.1.2 ∧ ¬ (p ∣ x.1.1) ∧ 210 ∣ x.2 ∧
            x.2 ^ 2 % (p * x.1.2) ^ 2 = x.1.1 ^ g₀ % (p * x.1.2) ^ 2 := by
        intro x hx
        simp only [sieveTAll, Finset.mem_filter] at hx ⊢
        rcases hx with ⟨⟨hxP, hcop, h210, _⟩, hpn, hpt2⟩
        exact ⟨hxP, hcop, hpn, h210, sieve_dvd_to_mod hT1 hM1 hM_sq hp.pos hxP hpt2⟩
      refine (Finset.card_le_card hsub_all).trans_eq ?_
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hcop : Nat.Coprime n t
      · by_cases hpn : ¬ (p ∣ n)
        · rw [ite_eq_left hcop, ite_eq_left hpn, Finset.card_filter]
          refine Finset.sum_congr rfl fun m _ ↦ if_congr ?_ rfl rfl
          exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hcop, hpn, h⟩⟩
        · rw [ite_eq_left hcop, ite_eq_right hpn]
          exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hpn h.2.1
      · rw [ite_eq_right hcop]
        exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hcop h.1
    have hfibR : (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card : ℝ) ≤
        ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
          (if Nat.Coprime n t then
            if ¬ (p ∣ n) then
              (((Finset.Icc 1 M).filter
                (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card : ℝ)
            else 0
          else 0) := by
      have hcast : (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
          ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card : ℝ) ≤
          ((∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
            if Nat.Coprime n t then
              if ¬ (p ∣ n) then
                ((Finset.Icc 1 M).filter
                  (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card
              else 0
            else 0 : ℕ) : ℝ) := by exact_mod_cast hfib
      refine hcast.trans_eq ?_
      push_cast; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> simp
    refine hfibR.trans ?_
    have hterm_nt : ∀ n ∈ sieveNSet N, ∀ t ∈ sieveTSet T,
        (if Nat.Coprime n t then
          if ¬ (p ∣ n) then
            (((Finset.Icc 1 M).filter
              (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card : ℝ)
          else 0
        else 0) ≤
        (2 * sieveMT T M / ((p : ℝ) ^ 2) + 2) *
          (if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0) := by
      intro n _ t ht
      by_cases hcop : Nat.Coprime n t
      · rw [ite_eq_left hcop, ite_eq_left hcop]
        by_cases hpn : ¬ (p ∣ n)
        · rw [ite_eq_left hpn]
          have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
          have ht1 : 1 ≤ t := hT1.trans htIcc.1
          have hcop210_pt : Nat.Coprime 210 (p * t) :=
            (coprime_420_or_210_of_prime_ge_11 (Or.inr rfl) hp hp11).mul_right (sieveT_cop210 ht)
          have hub := (card_Icc_mul_sqRoots_bounds (by omega) (Nat.mul_pos hp.pos ht1)
            hcop210_pt M (a := n ^ g₀)).2
          have hp_not_ng : ¬ (p ∣ n ^ g₀) := fun h ↦ hpn (hp.dvd_of_dvd_pow h)
          have hsq_le := card_sqRootsModSq_mul_prime_le (sieveT_sf ht) hp (by omega) hp_not_ng
          have hubR : (((Finset.Icc 1 M).filter
              (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card : ℝ) ≤
              2 * ((sqRootsModSq (n ^ g₀) t).card : ℝ) *
                (((M / (210 * (p * t) ^ 2) : ℕ) : ℝ) + 1) := by
            have hnat : ((Finset.Icc 1 M).filter
                (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card ≤
                2 * (sqRootsModSq (n ^ g₀) t).card * (M / (210 * (p * t) ^ 2) + 1) :=
              hub.trans (Nat.mul_le_mul_right _ hsq_le)
            exact_mod_cast hnat
          have hMT_nn : 0 ≤ sieveMT T M := sieveMT_nonneg T M
          have hdiv_le : ((M / (210 * (p * t) ^ 2) : ℕ) : ℝ) ≤ sieveMT T M / ((p : ℝ) ^ 2) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
            have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
            have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
            have h1 : ((M / (210 * (p * t) ^ 2) : ℕ) : ℝ) ≤
                (M : ℝ) / (210 * ((p : ℝ) * (t : ℝ)) ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self M (210 * (p * t) ^ 2)
            refine h1.trans ?_
            unfold sieveMT
            rw [show (M : ℝ) / (210 * (T : ℝ) ^ 2) / (p : ℝ) ^ 2 =
              (M : ℝ) / (210 * ((p : ℝ) * (T : ℝ)) ^ 2) by ring]
            refine div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) ?_
            have hTt : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast htIcc.1
            gcongr
          calc (((Finset.Icc 1 M).filter
                (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card : ℝ)
              ≤ 2 * ((sqRootsModSq (n ^ g₀) t).card : ℝ) *
                  (sieveMT T M / ((p : ℝ) ^ 2) + 1) :=
                hubR.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            _ = (2 * sieveMT T M / ((p : ℝ) ^ 2) + 2) * ((sqRootsModSq (n ^ g₀) t).card : ℝ) := by
                ring
        · rw [ite_eq_right hpn]
          have hMT_nn : 0 ≤ sieveMT T M := sieveMT_nonneg T M
          positivity
      · rw [ite_eq_right hcop, ite_eq_right hcop, mul_zero]
    calc ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T, _
        ≤ ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T, (2 * sieveMT T M / ((p : ℝ) ^ 2) + 2) *
            (if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0) :=
          Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun t ht ↦ hterm_nt n hn t ht
      _ = (2 * sieveMT T M / ((p : ℝ) ^ 2) + 2) * sieveW g₀ N T := by
          unfold sieveW; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
  have hPsm_sub : P_sm ⊆ Finset.Ioc 10 S₀ := fun p hp ↦ by
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
  have hPsm_card : (P_sm.card : ℝ) ≤ (S₀ : ℝ) := by
    have : P_sm.card ≤ S₀ := (Finset.card_le_card hPsm_sub).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast this
  have hW_nn : 0 ≤ sieveW g₀ N T := sieveW_nonneg g₀ N T
  have hMT_nn : 0 ≤ sieveMT T M := sieveMT_nonneg T M
  calc ((sieveB1a g₀ N T M S₀).card : ℝ)
      ≤ ∑ p ∈ P_sm, (2 * sieveMT T M / ((p : ℝ) ^ 2) + 2) * sieveW g₀ N T :=
        h1.trans (Finset.sum_le_sum hterm_p)
    _ = 2 * sieveMT T M * sieveW g₀ N T * (∑ p ∈ P_sm, (1 : ℝ) / ((p : ℝ) ^ 2)) +
          2 * (P_sm.card : ℝ) * sieveW g₀ N T := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          add_mul, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ by ring
        · ring
    _ ≤ 2 * sieveMT T M * sieveW g₀ N T *
          (∑ a ∈ Finset.Ioc 10 S₀, (1 : ℝ) / ((a : ℝ) ^ 2)) +
          2 * (S₀ : ℝ) * sieveW g₀ N T := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by gcongr)
        exact Finset.sum_le_sum_of_subset_of_nonneg hPsm_sub fun _ _ _ ↦ by positivity
    _ ≤ 2 * sieveMT T M * sieveW g₀ N T * ((1 : ℝ) / 10) + 2 * (S₀ : ℝ) * sieveW g₀ N T := by
        gcongr; exact sum_inv_sq_tail_le (by omega) S₀
    _ = ((1 : ℝ) / 5) * sieveMT T M * sieveW g₀ N T + 2 * (S₀ : ℝ) * sieveW g₀ N T := by ring

private lemma card_sieveB1b_upper {g₀ N T M A₀ S₀ : ℕ} {Dmax : ℝ}
    (hg₀_odd : Odd g₀) (hN3 : 3 ≤ N) (hT1 : 1 ≤ T) (hM1 : 1 ≤ M)
    (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hA₀ : 1 ≤ A₀) (hS₀ : 10 ≤ S₀) (hDmax_nn : 0 ≤ Dmax)
    (hDdivT : ∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ Dmax) :
    ((sieveB1b g₀ N T M S₀).card : ℝ) ≤
      sieveMT T M * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) / 10 +
        (S₀ : ℝ) * sievePV N T A₀ Dmax) + (S₀ : ℝ) * sieveW g₀ N T := by
  have hcop_420_T : ∀ (p_t t : ℕ),
      t ∈ (Finset.Icc T (T + T / 8)).filter (fun t ↦ Squarefree t ∧ t % 210 = 1 % 210 ∧ p_t ∣ t) →
      Nat.Coprime 420 t := by
    intro _ t ht
    have hm : t % 210 = 1 := (Finset.mem_filter.mp ht).2.2.1
    have hcop210 : Nat.Coprime 210 t := by rw [Nat.Coprime, Nat.gcd_rec, hm]; norm_num
    rw [show (420 : ℕ) = 2 * 210 by norm_num]
    exact (hcop210.coprime_dvd_left (by norm_num : 2 ∣ 210)).mul_left hcop210
  have hcop_210_N : ∀ (p_n n : ℕ),
      n ∈ (Finset.Icc N (2 * N)).filter (fun n ↦ Squarefree n ∧ n % 420 = 1 % 420 ∧ p_n ∣ n) →
      Nat.Coprime 210 n := by
    intro _ n hn
    have hm : n % 420 = 1 := (Finset.mem_filter.mp hn).2.2.1
    have hcop420 : Nat.Coprime 420 n := by rw [Nat.Coprime, Nat.gcd_rec, hm]; norm_num
    exact hcop420.coprime_dvd_left (by norm_num : 210 ∣ 420)
  let P_sm := (Finset.Icc 11 S₀).filter Nat.Prime
  have hsub : sieveB1b g₀ N T M S₀ ⊆ P_sm.biUnion (fun p ↦ (sieveTAll g₀ N T M).filter
      fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxA, p, hpf, hpS, hpm⟩
    have hp := Nat.prime_of_mem_primeFactors hpf
    have hpn := Nat.dvd_of_mem_primeFactors hpf
    have hn_m := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxA).1).1).1
    have hp11 : 11 ≤ p :=
      prime_ge_11_of_mod_eq_one (Or.inl rfl) (Finset.mem_filter.mp hn_m).2.2 hp hpn
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp11, hpS⟩, hp⟩,
      Finset.mem_filter.mpr ⟨hxA, hpn, hpm⟩⟩
  have h1 : ((sieveB1b g₀ N T M S₀).card : ℝ) ≤ ∑ p ∈ P_sm,
      (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hPV_nn : 0 ≤ sievePV N T A₀ Dmax := sievePV_nonneg hN3 hDmax_nn
  have hW_nn : 0 ≤ sieveW g₀ N T := sieveW_nonneg g₀ N T
  have hMT_nn : 0 ≤ sieveMT T M := sieveMT_nonneg T M
  have hterm_p : ∀ p ∈ P_sm,
      (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2).card : ℝ) ≤
      sieveMT T M * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) / ((p : ℝ) ^ 2) +
        sievePV N T A₀ Dmax) + sieveW g₀ N T := by
    intro p hp_mem
    have hp' := Finset.mem_filter.mp hp_mem
    have hpIcc := Finset.mem_Icc.mp hp'.1
    have hp := hp'.2
    let Np := (sieveNSet N).filter (fun n ↦ p ∣ n)
    let Wp : ℝ := ∑ n ∈ Np, ∑ t ∈ sieveTSet T,
      if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0
    have hfib : ((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2).card ≤
        ∑ n ∈ Np, ∑ t ∈ sieveTSet T,
          if Nat.Coprime n t then
            ((Finset.Icc 1 M).filter
              (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card
          else 0 := by
      have hsub_all : (sieveTAll g₀ N T M).filter (fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2) ⊆
          ((Np ×ˢ sieveTSet T) ×ˢ Finset.Icc 1 M).filter fun x : (ℕ × ℕ) × ℕ ↦
            Nat.Coprime x.1.1 x.1.2 ∧ (210 * p) ∣ x.2 ∧
            x.2 ^ 2 % x.1.2 ^ 2 = x.1.1 ^ g₀ % x.1.2 ^ 2 := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxA, hpn, hpm⟩
        rcases Finset.mem_filter.mp hxA with ⟨hxP, hcop, h210, ht2⟩
        have hcop210p : Nat.Coprime 210 p :=
          coprime_420_or_210_of_prime_ge_11 (Or.inr rfl) hp hpIcc.1
        have hmod := sieve_dvd_to_mod hT1 hM1 hM_sq le_rfl hxP (by simpa using ht2)
        have hnt := Finset.mem_product.mp (Finset.mem_product.mp hxP).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hnt.1, hpn⟩, hnt.2⟩,
            (Finset.mem_product.mp hxP).2⟩,
          hcop, hcop210p.mul_dvd_of_dvd_of_dvd h210 hpm, by simpa using hmod⟩
      refine (Finset.card_le_card hsub_all).trans_eq ?_
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hcop : Nat.Coprime n t
      · rw [ite_eq_left hcop, Finset.card_filter]
        refine Finset.sum_congr rfl fun m _ ↦ if_congr ?_ rfl rfl
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcop, h⟩⟩
      · rw [ite_eq_right hcop]
        exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hcop h.1
    have hle_Wp : (((sieveTAll g₀ N T M).filter
        fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2).card : ℝ) ≤
        (sieveMT T M / (p : ℝ) + 1) * Wp := by
      have hfibR : (((sieveTAll g₀ N T M).filter
          fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2).card : ℝ) ≤
          ∑ n ∈ Np, ∑ t ∈ sieveTSet T,
            if Nat.Coprime n t then
              (((Finset.Icc 1 M).filter
                (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ)
            else 0 := by
        have hc : (((sieveTAll g₀ N T M).filter
            fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2).card : ℝ) ≤
            ((∑ n ∈ Np, ∑ t ∈ sieveTSet T,
              if Nat.Coprime n t then
                ((Finset.Icc 1 M).filter
                  (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card
              else 0 : ℕ) : ℝ) := by exact_mod_cast hfib
        refine hc.trans_eq ?_; push_cast
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      refine hfibR.trans ?_
      have hnt : ∀ n ∈ Np, ∀ t ∈ sieveTSet T,
          (if Nat.Coprime n t then
            (((Finset.Icc 1 M).filter
              (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ)
          else 0) ≤
          (sieveMT T M / (p : ℝ) + 1) *
            (if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0) := by
        intro n hn t ht
        by_cases hcop : Nat.Coprime n t
        · rw [ite_eq_left hcop, ite_eq_left hcop]
          have hpn : p ∣ n := (Finset.mem_filter.mp hn).2
          have hcop_210p_t : Nat.Coprime (210 * p) t :=
            (sieveT_cop210 ht).mul_left (hcop.coprime_dvd_left hpn)
          have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
          have hub := (card_Icc_mul_sqRoots_bounds (Nat.mul_pos (by omega) hp.pos)
            (hT1.trans htIcc.1) hcop_210p_t M (a := n ^ g₀)).2
          have hubR : (((Finset.Icc 1 M).filter
              (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ) ≤
              ((sqRootsModSq (n ^ g₀) t).card : ℝ) *
                (((M / (210 * p * t ^ 2) : ℕ) : ℝ) + 1) := by exact_mod_cast hub
          have hdiv : ((M / (210 * p * t ^ 2) : ℕ) : ℝ) ≤ sieveMT T M / (p : ℝ) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
            have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
            have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (hT1.trans htIcc.1)
            have h1 : ((M / (210 * p * t ^ 2) : ℕ) : ℝ) ≤
                (M : ℝ) / (210 * (p : ℝ) * (t : ℝ) ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self M (210 * p * t ^ 2)
            refine h1.trans ?_
            unfold sieveMT
            rw [show (M : ℝ) / (210 * (T : ℝ) ^ 2) / (p : ℝ) =
              (M : ℝ) / (210 * (p : ℝ) * (T : ℝ) ^ 2) by ring]
            refine div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) ?_
            have hTt : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast htIcc.1
            gcongr
          calc _ ≤ ((sqRootsModSq (n ^ g₀) t).card : ℝ) * (sieveMT T M / (p : ℝ) + 1) :=
                hubR.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
            _ = (sieveMT T M / (p : ℝ) + 1) * ((sqRootsModSq (n ^ g₀) t).card : ℝ) := mul_comm _ _
        · rw [ite_eq_right hcop, ite_eq_right hcop, mul_zero]
      calc ∑ n ∈ Np, ∑ t ∈ sieveTSet T, _
          ≤ ∑ n ∈ Np, ∑ t ∈ sieveTSet T, (sieveMT T M / (p : ℝ) + 1) *
              (if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0) :=
            Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun t ht ↦ hnt n hn t ht
        _ = (sieveMT T M / (p : ℝ) + 1) * Wp := by
            dsimp only [Wp]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
    have hWp_le_W : Wp ≤ sieveW g₀ N T := by
      unfold sieveW; dsimp only [Wp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hWp_pv : Wp ≤ (Np.card : ℝ) * ((sieveTSet T).card : ℝ) + sievePV N T A₀ Dmax := by
      have hle_full : Wp ≤ ∑ n ∈ Np, ∑ t ∈ sieveTSet T,
          ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
        by_cases hcop : Nat.Coprime n t
        · rw [ite_eq_left hcop]
          rw [card_sqRootsModSq_eq_sum_jacobi (sieveT_odd ht) (sieveT_sf ht) (hcop.pow_left g₀)]
          exact (Finset.sum_congr rfl fun d _ ↦ by rw [jacobiSym_pow_odd n d hg₀_odd]).le
        · rw [ite_eq_right hcop]
          exact sum_jacobiSym_divisors_nonneg n (sieveT_odd ht) (sieveT_sf ht)
      have hdecomp : ∑ n ∈ Np, ∑ t ∈ sieveTSet T, ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) =
          (Np.card : ℝ) * ((sieveTSet T).card : ℝ) +
          ∑ n ∈ Np, ∑ t ∈ sieveTSet T, ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ) := by
        have h1 : ∀ n ∈ Np, ∀ t ∈ sieveTSet T,
            ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) =
              1 + ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ) := by
          intro n _ t ht
          have h1mem : 1 ∈ t.divisors := Nat.one_mem_divisors.mpr (sieveT_sf ht).ne_zero
          rw [← Finset.add_sum_erase _ _ h1mem, jacobiSym.one_right]; simp
        calc ∑ n ∈ Np, ∑ t ∈ sieveTSet T, ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)
            = ∑ n ∈ Np, ∑ t ∈ sieveTSet T,
                (1 + ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ)) :=
              Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun t ht ↦ h1 n hn t ht
          _ = (Np.card : ℝ) * ((sieveTSet T).card : ℝ) + _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hPV_p1 : |∑ n ∈ Np, ∑ t ∈ sieveTSet T,
          ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ)| ≤ sievePV N T A₀ Dmax := by
        unfold sievePV
        have hNp_eq : Np = (Finset.Icc N (2 * N)).filter
            (fun n ↦ Squarefree n ∧ n % 420 = 1 % 420 ∧ p ∣ n) := by
          ext n; simp only [Np, sieveNSet, Finset.mem_filter]; tauto
        have hT_eq : sieveTSet T = (Finset.Icc T (T + T / 8)).filter
            (fun t ↦ Squarefree t ∧ t % 210 = 1 % 210 ∧ 1 ∣ t) := by
          ext t; simp [sieveTSet]
        rw [hNp_eq, hT_eq]
        exact PaperLib.NumberTheory.ClassFieldHecke.abs_double_sum_jacobi_le
          hN3 (by omega) hT1 (by omega)
          (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
          hp.one_le le_rfl hA₀ hDdivT (hcop_420_T 1) (hcop_210_N p)
      linarith [le_abs_self (∑ n ∈ Np, ∑ t ∈ sieveTSet T,
        ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ))]
    have hNp_le : (Np.card : ℝ) ≤ ((N : ℝ) / 420 + (S₀ : ℝ)) / (p : ℝ) := by
      have heq : Np = (Finset.Icc N (2 * N)).filter
          (fun n ↦ Squarefree n ∧ n % 420 = 1 ∧ p ∣ n) := by
        ext n; simp only [Np, sieveNSet, Finset.mem_filter]; tauto
      have h1 := heq ▸ card_Icc_modEq_dvd_prime_le (L := N) (R := 2 * N)
        (by omega) (Or.inl rfl) hp hpIcc.1
      rw [show 2 * N - N = N by omega] at h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hp_le_S : (p : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hpIcc.2
      refine h1.trans ?_; rw [add_div, div_div]
      have : (1 : ℝ) ≤ (S₀ : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hp_le_S
      linarith
    have hPV_div : sievePV N T A₀ Dmax / (p : ℝ) ≤ sievePV N T A₀ Dmax :=
      div_le_self hPV_nn (by exact_mod_cast hp.one_le)
    have hWp_div : Wp / (p : ℝ) ≤
        (((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) / ((p : ℝ) ^ 2) +
          sievePV N T A₀ Dmax := by
      calc Wp / (p : ℝ)
          ≤ ((Np.card : ℝ) * ((sieveTSet T).card : ℝ) + sievePV N T A₀ Dmax) / (p : ℝ) := by
              gcongr
        _ = (Np.card : ℝ) * ((sieveTSet T).card : ℝ) / (p : ℝ) +
              sievePV N T A₀ Dmax / (p : ℝ) := add_div _ _ _
        _ ≤ ((((N : ℝ) / 420 + (S₀ : ℝ)) / (p : ℝ)) * ((sieveTSet T).card : ℝ)) / (p : ℝ) +
              sievePV N T A₀ Dmax := by gcongr
        _ = (((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) / ((p : ℝ) ^ 2) +
              sievePV N T A₀ Dmax := by ring
    have hmul_eq : (sieveMT T M / (p : ℝ) + 1) * Wp = sieveMT T M * (Wp / (p : ℝ)) + Wp := by ring
    calc (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦ p ∣ x.1.1 ∧ p ∣ x.2).card : ℝ)
        ≤ sieveMT T M * (Wp / (p : ℝ)) + Wp := by linarith
      _ ≤ sieveMT T M * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) / ((p : ℝ) ^ 2) +
            sievePV N T A₀ Dmax) + sieveW g₀ N T := by gcongr
  have hPsm_sub : P_sm ⊆ Finset.Ioc 10 S₀ := fun p hp ↦ by
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
  have hPsm_card : (P_sm.card : ℝ) ≤ (S₀ : ℝ) := by
    have : P_sm.card ≤ S₀ := (Finset.card_le_card hPsm_sub).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast this
  calc ((sieveB1b g₀ N T M S₀).card : ℝ)
      ≤ ∑ p ∈ P_sm, (sieveMT T M *
          ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) / ((p : ℝ) ^ 2) +
            sievePV N T A₀ Dmax) + sieveW g₀ N T) :=
        h1.trans (Finset.sum_le_sum hterm_p)
    _ = sieveMT T M * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) *
          (∑ p ∈ P_sm, (1 : ℝ) / ((p : ℝ) ^ 2)) + (P_sm.card : ℝ) * sievePV N T A₀ Dmax) +
          (P_sm.card : ℝ) * sieveW g₀ N T := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h1s : (∑ p ∈ P_sm, sieveMT T M *
            ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) / ((p : ℝ) ^ 2))) =
            sieveMT T M * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) *
              (∑ p ∈ P_sm, (1 : ℝ) / ((p : ℝ) ^ 2))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
        linarith
    _ ≤ sieveMT T M * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) *
          (∑ a ∈ Finset.Ioc 10 S₀, (1 : ℝ) / ((a : ℝ) ^ 2)) + (S₀ : ℝ) * sievePV N T A₀ Dmax) +
          (S₀ : ℝ) * sieveW g₀ N T := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_le_mul_of_nonneg_right hPsm_card hPV_nn)) hMT_nn)
          (mul_le_mul_of_nonneg_right hPsm_card hW_nn)
        exact Finset.sum_le_sum_of_subset_of_nonneg hPsm_sub fun _ _ _ ↦ by positivity
    _ ≤ sieveMT T M * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) *
          ((1 : ℝ) / 10) + (S₀ : ℝ) * sievePV N T A₀ Dmax) + (S₀ : ℝ) * sieveW g₀ N T := by
        gcongr; exact sum_inv_sq_tail_le (by omega) S₀
    _ = _ := by ring

private lemma card_sieveB2a_upper {g₀ N T M S₀ : ℕ} {Dmax : ℝ}
    (hN3 : 3 ≤ N) (hT1 : 1 ≤ T) (hM1 : 1 ≤ M) (hM_sq : 4 * M ^ 2 ≤ N ^ g₀)
    (hS₀ : 10 ≤ S₀) (hDmax_nn : 0 ≤ Dmax)
    (hDdivT : ∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ Dmax)
    (hDdivN : ∀ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ≤ Dmax) :
    ((sieveB2a g₀ N T M S₀).card : ℝ) ≤
      ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax ^ 2 *
        (sieveMT T M / (S₀ : ℝ) + 1) := by
  have hMT_nn : 0 ≤ sieveMT T M := sieveMT_nonneg T M
  have hsub : sieveB2a g₀ N T M S₀ ⊆
      ((sieveNSet N ×ˢ sieveTSet T) ×ˢ Finset.Icc 1 M).filter fun x : (ℕ × ℕ) × ℕ ↦
        Nat.Coprime x.1.1 x.1.2 ∧
        ∃ p ∈ x.1.1.primeFactors.filter (fun p ↦ S₀ < p),
          (210 * p) ∣ x.2 ∧ x.2 ^ 2 % x.1.2 ^ 2 = x.1.1 ^ g₀ % x.1.2 ^ 2 := by
    intro x hx
    simp only [sieveB2a, sieveTAll, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨⟨hxP, hcop, h210, ht2⟩, p, hpf, hpS, hpm⟩
    have hp := Nat.prime_of_mem_primeFactors hpf
    have hcop210p : Nat.Coprime 210 p :=
      coprime_420_or_210_of_prime_ge_11 (Or.inr rfl) hp (by omega)
    exact ⟨hxP, hcop, p, ⟨hpf, hpS⟩,
      hcop210p.mul_dvd_of_dvd_of_dvd h210 hpm,
      by simpa using sieve_dvd_to_mod hT1 hM1 hM_sq le_rfl hxP (by simpa using ht2)⟩
  have hfib : (sieveB2a g₀ N T M S₀).card ≤ ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
      if Nat.Coprime n t then
        ∑ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p),
          ((Finset.Icc 1 M).filter
            (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card
      else 0 := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hcop : Nat.Coprime n t
    · rw [ite_eq_left hcop]
      have h1 : (∑ m ∈ Finset.Icc 1 M,
          if Nat.Coprime n t ∧ ∃ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p),
            210 * p ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2 then 1 else 0) =
          ((Finset.Icc 1 M).filter (fun m ↦ ∃ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p),
            210 * p ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun m _ ↦ if_congr ?_ rfl rfl
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcop, h⟩⟩
      rw [h1]
      have hbu : (Finset.Icc 1 M).filter (fun m ↦ ∃ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p),
          210 * p ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2) ⊆
          (n.primeFactors.filter (fun p ↦ S₀ < p)).biUnion (fun p ↦
            (Finset.Icc 1 M).filter (fun m ↦ 210 * p ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)) := by
        intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmI, p, hp, hd, hsq⟩
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hmI, hd, hsq⟩⟩
      exact (Finset.card_le_card hbu).trans Finset.card_biUnion_le
    · rw [ite_eq_right hcop]
      exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hcop h.1).le
  have hfibR : ((sieveB2a g₀ N T M S₀).card : ℝ) ≤ ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
      if Nat.Coprime n t then
        ∑ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p),
          (((Finset.Icc 1 M).filter
            (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ)
      else 0 := by
    have hc : ((sieveB2a g₀ N T M S₀).card : ℝ) ≤ ((∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
        if Nat.Coprime n t then
          ∑ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p),
            ((Finset.Icc 1 M).filter
              (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card
        else 0 : ℕ) : ℝ) := by exact_mod_cast hfib
    refine hc.trans_eq ?_; push_cast
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  refine hfibR.trans ?_
  have hterm_nt : ∀ n ∈ sieveNSet N, ∀ t ∈ sieveTSet T,
      (if Nat.Coprime n t then
        ∑ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p),
          (((Finset.Icc 1 M).filter
            (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ)
      else 0) ≤ Dmax ^ 2 * (sieveMT T M / (S₀ : ℝ) + 1) := by
    intro n hn t ht
    by_cases hcop : Nat.Coprime n t
    · rw [ite_eq_left hcop]
      have hnIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
      have hsq_le : ((sqRootsModSq (n ^ g₀) t).card : ℝ) ≤ Dmax := by
        have h1 := card_sqRootsModSq_le_divisors (sieveT_odd ht) (hcop.pow_left g₀)
        have h1R : ((sqRootsModSq (n ^ g₀) t).card : ℝ) ≤ (t.divisors.card : ℝ) := by
          exact_mod_cast h1
        exact h1R.trans (hDdivT t (Finset.mem_Icc.mpr ⟨by omega, htIcc.2⟩))
      have hpf_card : ((n.primeFactors.filter (fun p ↦ S₀ < p)).card : ℝ) ≤ Dmax := by
        have hsub_pf : n.primeFactors.filter (fun p ↦ S₀ < p) ⊆ n.divisors := fun p hp ↦
          Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1, by omega⟩
        have h1R : ((n.primeFactors.filter (fun p ↦ S₀ < p)).card : ℝ) ≤
            (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_pf
        exact h1R.trans (hDdivN n (Finset.mem_Icc.mpr ⟨by omega, hnIcc.2⟩))
      have hp_bound : ∀ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p),
          (((Finset.Icc 1 M).filter
            (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ) ≤
          Dmax * (sieveMT T M / (S₀ : ℝ) + 1) := by
        intro p hp_mem
        have hp_f := Finset.mem_filter.mp hp_mem
        have hp := Nat.prime_of_mem_primeFactors hp_f.1
        have hpn := Nat.dvd_of_mem_primeFactors hp_f.1
        have hcop_210p_t : Nat.Coprime (210 * p) t :=
          (sieveT_cop210 ht).mul_left (hcop.coprime_dvd_left hpn)
        have hub := (card_Icc_mul_sqRoots_bounds (Nat.mul_pos (by omega) hp.pos)
          (hT1.trans htIcc.1) hcop_210p_t M (a := n ^ g₀)).2
        have hubR : (((Finset.Icc 1 M).filter
            (fun m ↦ (210 * p) ∣ m ∧ m ^ 2 % t ^ 2 = n ^ g₀ % t ^ 2)).card : ℝ) ≤
            ((sqRootsModSq (n ^ g₀) t).card : ℝ) *
            (((M / (210 * p * t ^ 2) : ℕ) : ℝ) + 1) := by exact_mod_cast hub
        have hdiv : ((M / (210 * p * t ^ 2) : ℕ) : ℝ) ≤ sieveMT T M / (S₀ : ℝ) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          have hS_pos : (0 : ℝ) < (S₀ : ℝ) := by exact_mod_cast (by omega : 0 < S₀)
          have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
          have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (hT1.trans htIcc.1)
          have h1 : ((M / (210 * p * t ^ 2) : ℕ) : ℝ) ≤
              (M : ℝ) / (210 * (p : ℝ) * (t : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self M (210 * p * t ^ 2)
          refine h1.trans ?_
          unfold sieveMT
          rw [show (M : ℝ) / (210 * (T : ℝ) ^ 2) / (S₀ : ℝ) =
            (M : ℝ) / (210 * (S₀ : ℝ) * (T : ℝ) ^ 2) by ring]
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) ?_
          have hSp : (S₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : S₀ ≤ p)
          have hTt : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast htIcc.1
          gcongr
        calc _ ≤ ((sqRootsModSq (n ^ g₀) t).card : ℝ) * (sieveMT T M / (S₀ : ℝ) + 1) :=
              hubR.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
          _ ≤ Dmax * (sieveMT T M / (S₀ : ℝ) + 1) := by gcongr
      calc ∑ p ∈ n.primeFactors.filter (fun p ↦ S₀ < p), _
          ≤ ∑ _p ∈ n.primeFactors.filter (fun p ↦ S₀ < p), (Dmax * (sieveMT T M / (S₀ : ℝ) + 1)) :=
            Finset.sum_le_sum hp_bound
        _ = ((n.primeFactors.filter (fun p ↦ S₀ < p)).card : ℝ) *
              (Dmax * (sieveMT T M / (S₀ : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Dmax * (Dmax * (sieveMT T M / (S₀ : ℝ) + 1)) := by gcongr
        _ = Dmax ^ 2 * (sieveMT T M / (S₀ : ℝ) + 1) := by ring
    · rw [ite_eq_right hcop]; positivity
  calc ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T, _
      ≤ ∑ _n ∈ sieveNSet N, ∑ _t ∈ sieveTSet T, (Dmax ^ 2 * (sieveMT T M / (S₀ : ℝ) + 1)) :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun t ht ↦ hterm_nt n hn t ht
    _ = ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax ^ 2 *
          (sieveMT T M / (S₀ : ℝ) + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma card_sieveB2b_upper {g₀ N T M S₀ Y : ℕ} {Dmax : ℝ}
    (hT1 : 1 ≤ T) (hM1 : 1 ≤ M) (hM_sq : 4 * M ^ 2 ≤ N ^ g₀)
    (hS₀ : 10 ≤ S₀) (hDmax_nn : 0 ≤ Dmax)
    (hDdivT : ∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ Dmax) :
    ((sieveB2b g₀ N T M S₀ Y).card : ℝ) ≤
      2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
        (sieveMT T M / (S₀ : ℝ) + (Y : ℝ)) := by
  let P_md := (Finset.Ioc S₀ Y).filter Nat.Prime
  have hsub : sieveB2b g₀ N T M S₀ Y ⊆ P_md.biUnion (fun p ↦ (sieveTAll g₀ N T M).filter
      fun x : (ℕ × ℕ) × ℕ ↦ ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2) := by
    intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxA, p, hp, hpn, hpt2⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hxA, hpn, hpt2⟩⟩
  have h1 : ((sieveB2b g₀ N T M S₀ Y).card : ℝ) ≤ ∑ p ∈ P_md,
      (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm_p : ∀ p ∈ P_md,
      (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card : ℝ) ≤
      2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
        (sieveMT T M / ((p : ℝ) ^ 2) + 1) := by
    intro p hp_mem
    have hp' := Finset.mem_filter.mp hp_mem
    have hpIoc := Finset.mem_Ioc.mp hp'.1
    have hp := hp'.2
    have hp11 : 11 ≤ p := by omega
    have hsub_all : (sieveTAll g₀ N T M).filter (fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2) ⊆
        ((sieveNSet N ×ˢ sieveTSet T) ×ˢ Finset.Icc 1 M).filter fun x : (ℕ × ℕ) × ℕ ↦
          Nat.Coprime x.1.1 x.1.2 ∧ ¬ (p ∣ x.1.1) ∧ 210 ∣ x.2 ∧
          x.2 ^ 2 % (p * x.1.2) ^ 2 = x.1.1 ^ g₀ % (p * x.1.2) ^ 2 := by
      intro x hx
      simp only [sieveTAll, Finset.mem_filter] at hx ⊢
      rcases hx with ⟨⟨hxP, hcop, h210, _⟩, hpn, hpt2⟩
      exact ⟨hxP, hcop, hpn, h210, sieve_dvd_to_mod hT1 hM1 hM_sq hp.pos hxP hpt2⟩
    have hfib : ((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card ≤
        ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
          if Nat.Coprime n t ∧ ¬ (p ∣ n) then
            ((Finset.Icc 1 M).filter
              (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card
          else 0 := by
      refine (Finset.card_le_card hsub_all).trans_eq ?_
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hcond : Nat.Coprime n t ∧ ¬ (p ∣ n)
      · rw [ite_eq_left hcond, Finset.card_filter]
        refine Finset.sum_congr rfl fun m _ ↦ if_congr ?_ rfl rfl
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hcond.1, hcond.2, h⟩⟩
      · rw [ite_eq_right hcond]
        exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hcond ⟨h.1, h.2.1⟩
    have hfibR : (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
        ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card : ℝ) ≤
        ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
          if Nat.Coprime n t ∧ ¬ (p ∣ n) then
            (((Finset.Icc 1 M).filter
              (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card : ℝ)
          else 0 := by
      have hc : (((sieveTAll g₀ N T M).filter fun x : (ℕ × ℕ) × ℕ ↦
          ¬ (p ∣ x.1.1) ∧ (p * x.1.2) ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2).card : ℝ) ≤
          ((∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T,
            if Nat.Coprime n t ∧ ¬ (p ∣ n) then
              ((Finset.Icc 1 M).filter
                (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card
            else 0 : ℕ) : ℝ) := by exact_mod_cast hfib
      refine hc.trans_eq ?_; push_cast
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    refine hfibR.trans ?_
    have hMT_nn : 0 ≤ sieveMT T M := sieveMT_nonneg T M
    have hnt : ∀ n ∈ sieveNSet N, ∀ t ∈ sieveTSet T,
        (if Nat.Coprime n t ∧ ¬ (p ∣ n) then
          (((Finset.Icc 1 M).filter
            (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card : ℝ)
        else 0) ≤ 2 * Dmax * (sieveMT T M / ((p : ℝ) ^ 2) + 1) := by
      intro n _ t ht
      by_cases hcond : Nat.Coprime n t ∧ ¬ (p ∣ n)
      · rw [ite_eq_left hcond]
        have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
        have ht1 : 1 ≤ t := hT1.trans htIcc.1
        have hcop210_pt : Nat.Coprime 210 (p * t) :=
          (coprime_420_or_210_of_prime_ge_11 (Or.inr rfl) hp hp11).mul_right (sieveT_cop210 ht)
        have hub := (card_Icc_mul_sqRoots_bounds (by omega) (Nat.mul_pos hp.pos ht1)
          hcop210_pt M (a := n ^ g₀)).2
        have hp_not_ng : ¬ (p ∣ n ^ g₀) := fun h ↦ hcond.2 (hp.dvd_of_dvd_pow h)
        have hsq_le : (sqRootsModSq (n ^ g₀) (p * t)).card ≤ 2 * t.divisors.card :=
          (card_sqRootsModSq_mul_prime_le (sieveT_sf ht) hp (by omega) hp_not_ng).trans
            (Nat.mul_le_mul_left 2
              (card_sqRootsModSq_le_divisors (sieveT_odd ht) (hcond.1.pow_left g₀)))
        have hubR : (((Finset.Icc 1 M).filter
            (fun m ↦ 210 ∣ m ∧ m ^ 2 % (p * t) ^ 2 = n ^ g₀ % (p * t) ^ 2)).card : ℝ) ≤
            2 * (t.divisors.card : ℝ) * (((M / (210 * (p * t) ^ 2) : ℕ) : ℝ) + 1) := by
          exact_mod_cast hub.trans (Nat.mul_le_mul_right _ hsq_le)
        have htD : (t.divisors.card : ℝ) ≤ Dmax :=
          hDdivT t (Finset.mem_Icc.mpr ⟨by omega, htIcc.2⟩)
        have hdiv : ((M / (210 * (p * t) ^ 2) : ℕ) : ℝ) ≤ sieveMT T M / ((p : ℝ) ^ 2) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
          have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
          have h1 : ((M / (210 * (p * t) ^ 2) : ℕ) : ℝ) ≤
              (M : ℝ) / (210 * ((p : ℝ) * (t : ℝ)) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self M (210 * (p * t) ^ 2)
          refine h1.trans ?_
          unfold sieveMT
          rw [show (M : ℝ) / (210 * (T : ℝ) ^ 2) / (p : ℝ) ^ 2 =
            (M : ℝ) / (210 * ((p : ℝ) * (T : ℝ)) ^ 2) by ring]
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) ?_
          have hTt : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast htIcc.1
          gcongr
        calc _ ≤ 2 * (t.divisors.card : ℝ) * (sieveMT T M / ((p : ℝ) ^ 2) + 1) :=
              hubR.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          _ ≤ 2 * Dmax * (sieveMT T M / ((p : ℝ) ^ 2) + 1) := by gcongr
      · rw [ite_eq_right hcond]; positivity
    calc ∑ n ∈ sieveNSet N, ∑ t ∈ sieveTSet T, _
        ≤ ∑ _n ∈ sieveNSet N, ∑ _t ∈ sieveTSet T,
            (2 * Dmax * (sieveMT T M / ((p : ℝ) ^ 2) + 1)) :=
          Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun t ht ↦ hnt n hn t ht
      _ = 2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
            (sieveMT T M / ((p : ℝ) ^ 2) + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hPmd_card : (P_md.card : ℝ) ≤ (Y : ℝ) := by
    have : P_md.card ≤ Y := (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast this
  have hMT_nn : 0 ≤ sieveMT T M := sieveMT_nonneg T M
  calc ((sieveB2b g₀ N T M S₀ Y).card : ℝ)
      ≤ ∑ p ∈ P_md, (2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
          (sieveMT T M / ((p : ℝ) ^ 2) + 1)) := h1.trans (Finset.sum_le_sum hterm_p)
    _ = 2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
          (sieveMT T M * (∑ p ∈ P_md, (1 : ℝ) / ((p : ℝ) ^ 2)) + (P_md.card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.mul_sum]
        congr 2; refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ 2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
          (sieveMT T M * (∑ a ∈ Finset.Ioc S₀ Y, (1 : ℝ) / ((a : ℝ) ^ 2)) + (Y : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left ?_ hMT_nn) hPmd_card) (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ by positivity
    _ ≤ 2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
          (sieveMT T M * (1 / (S₀ : ℝ)) + (Y : ℝ)) := by
        gcongr; exact sum_inv_sq_tail_le (by omega) Y
    _ = 2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
          (sieveMT T M / (S₀ : ℝ) + (Y : ℝ)) := by ring

private lemma card_sieveB3_upper {g₀ N T M S₀ Y : ℕ} {Dmax D_Ng : ℝ}
    (hg₀3 : 3 ≤ g₀) (hT1 : 1 ≤ T) (hM1 : 1 ≤ M)
    (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hS₀ : 10 ≤ S₀) (hY : S₀ ≤ Y)
    (hDmax_nn : 0 ≤ Dmax) (hDNg_nn : 0 ≤ D_Ng)
    (hDdivN : ∀ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ≤ Dmax)
    (hDdivU : ∀ u ∈ Finset.Icc 1 ((2 * N) ^ g₀), (u.divisors.card : ℝ) ≤ D_Ng) :
    ((sieveB3 g₀ N T M Y).card : ℝ) ≤
      ((sieveNSet N).card : ℝ) * (((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2) *
        Dmax * D_Ng := by
  let K_hi := (2 * N) ^ g₀ / (Y * T) ^ 2
  let Sols (n k : ℕ) := (Finset.Icc 1 M ×ˢ Finset.Icc 1 ((2 * N) ^ g₀)).filter
    (fun q ↦ Nat.Coprime q.1 n ∧ q.1 ^ 2 + q.2 ^ 2 * k = n ^ g₀)
  let Cover := (sieveNSet N ×ˢ Finset.Icc 1 K_hi).biUnion fun nk ↦
    (Sols nk.1 nk.2).biUnion fun q ↦ q.2.divisors.image fun t ↦ ((nk.1, t), q.1)
  have hsub : sieveB3 g₀ N T M Y ⊆ Cover := by
    intro x hx
    simp only [sieveB3, sieveTAll, Finset.mem_filter] at hx
    rcases hx with ⟨⟨hxP, _, _, _⟩, hcop_mn, p, hp_pf, hpY, hpt2⟩
    have hp := Nat.prime_of_mem_primeFactors hp_pf
    have hn_m := (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).1
    have ht_m := (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).2
    have hm_m := (Finset.mem_product.mp hxP).2
    have hnIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_m).1
    have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht_m).1
    have hlt_ng := sieve_m_sq_lt_ng hM1 hM_sq hn_m hm_m
    let u := p * x.1.2
    let k := (x.1.1 ^ g₀ - x.2 ^ 2) / u ^ 2
    have hu_pos : 1 ≤ u := Nat.mul_pos hp.pos (by omega)
    have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hpt2) (pow_pos hu_pos 2)
    have hYT_le : (Y * T) ^ 2 ≤ u ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) htIcc.1) 2
    have hk_le : k ≤ K_hi := by
      refine (Nat.le_div_iff_mul_le (pow_pos (Nat.mul_pos (by omega) hT1) 2)).mpr ?_
      calc k * (Y * T) ^ 2
          ≤ k * u ^ 2 := Nat.mul_le_mul_left k hYT_le
        _ = x.1.1 ^ g₀ - x.2 ^ 2 := Nat.div_mul_cancel hpt2
        _ ≤ x.1.1 ^ g₀ := Nat.sub_le _ _
        _ ≤ (2 * N) ^ g₀ := Nat.pow_le_pow_left hnIcc.2 g₀
    have heq : x.2 ^ 2 + u ^ 2 * k = x.1.1 ^ g₀ := by
      have h1 : u ^ 2 * k = x.1.1 ^ g₀ - x.2 ^ 2 := Nat.mul_div_cancel' hpt2
      omega
    have hu_le : u ≤ (2 * N) ^ g₀ := by
      have h1 : u ≤ u ^ 2 := Nat.le_self_pow two_ne_zero u
      have h2 : u ^ 2 ≤ u ^ 2 * k := Nat.le_mul_of_pos_right _ hk1
      have h3 : x.1.1 ^ g₀ ≤ (2 * N) ^ g₀ := Nat.pow_le_pow_left hnIcc.2 g₀
      omega
    refine Finset.mem_biUnion.mpr ⟨(x.1.1, k), Finset.mem_product.mpr
      ⟨hn_m, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(x.2, u), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hm_m, Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩⟩, hcop_mn, heq⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨x.1.2, Nat.mem_divisors.mpr ⟨dvd_mul_left x.1.2 p, by omega⟩, rfl⟩
  have hcov_card : (Cover.card : ℝ) ≤ ((sieveNSet N).card : ℝ) * (K_hi : ℝ) * Dmax * D_Ng := by
    have h1 : Cover.card ≤ ∑ nk ∈ sieveNSet N ×ˢ Finset.Icc 1 K_hi,
        ∑ q ∈ Sols nk.1 nk.2, q.2.divisors.card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun nk _ ↦ ?_)
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ ↦ Finset.card_image_le)
    have h1R : (Cover.card : ℝ) ≤ ∑ nk ∈ sieveNSet N ×ˢ Finset.Icc 1 K_hi,
        ∑ q ∈ Sols nk.1 nk.2, (q.2.divisors.card : ℝ) := by exact_mod_cast h1
    refine h1R.trans ?_
    have hnk : ∀ nk ∈ sieveNSet N ×ˢ Finset.Icc 1 K_hi,
        ∑ q ∈ Sols nk.1 nk.2, (q.2.divisors.card : ℝ) ≤ Dmax * D_Ng := by
      intro nk hnk_mem
      have hn_m := (Finset.mem_product.mp hnk_mem).1
      have hk_m := Finset.mem_Icc.mp (Finset.mem_product.mp hnk_mem).2
      have hn_f := Finset.mem_filter.mp hn_m
      have hnIcc := Finset.mem_Icc.mp hn_f.1
      have hn_odd : Odd nk.1 :=
        Nat.odd_iff.mpr (Nat.ModEq.of_dvd (by norm_num : 2 ∣ 420)
          (hn_f.2.2.trans (by norm_num : 1 = 1 % 420)))
      have hsol_card : ((Sols nk.1 nk.2).card : ℝ) ≤ Dmax := by
        have hs := card_sols_sq_add_mul_sq_le_divisors (g₀ := g₀) hn_odd hn_f.2.1 (by omega)
          hk_m.1 (by omega) M ((2 * N) ^ g₀)
        have hsR : ((Sols nk.1 nk.2).card : ℝ) ≤ (nk.1.divisors.card : ℝ) := by exact_mod_cast hs
        exact hsR.trans (hDdivN nk.1 (Finset.mem_Icc.mpr ⟨by omega, hnIcc.2⟩))
      calc ∑ q ∈ Sols nk.1 nk.2, (q.2.divisors.card : ℝ)
          ≤ ∑ _q ∈ Sols nk.1 nk.2, D_Ng := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            exact hDdivU q.2 (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
        _ = ((Sols nk.1 nk.2).card : ℝ) * D_Ng := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Dmax * D_Ng := by gcongr
    calc ∑ nk ∈ sieveNSet N ×ˢ Finset.Icc 1 K_hi, ∑ q ∈ Sols nk.1 nk.2, (q.2.divisors.card : ℝ)
        ≤ ∑ _nk ∈ sieveNSet N ×ˢ Finset.Icc 1 K_hi, (Dmax * D_Ng) := Finset.sum_le_sum hnk
      _ = ((sieveNSet N ×ˢ Finset.Icc 1 K_hi).card : ℝ) * (Dmax * D_Ng) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((sieveNSet N).card : ℝ) * (K_hi : ℝ) * Dmax * D_Ng := by
          rw [Finset.card_product, Nat.card_Icc]; simp; ring
  have hKhi_le : (K_hi : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2 := by
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self ((2 * N) ^ g₀) ((Y * T) ^ 2)
  have hB3_le : ((sieveB3 g₀ N T M Y).card : ℝ) ≤ (Cover.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine (hB3_le.trans hcov_card).trans ?_
  gcongr

/-! ### Part 4c: Main Lower Bound for `T_good` -/

theorem card_T_good_lower_bound
    {g₀ N T M A₀ S₀ Y : ℕ} {Dmax D_Ng : ℝ}
    (hg₀3 : 3 ≤ g₀) (hg₀_odd : Odd g₀) (hN3 : 3 ≤ N) (hT1 : 1 ≤ T) (hM1 : 1 ≤ M)
    (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hA₀ : 1 ≤ A₀) (hS₀ : 10 ≤ S₀) (hY : S₀ ≤ Y)
    (hDmax_nn : 0 ≤ Dmax) (hDNg_nn : 0 ≤ D_Ng)
    (hDdivT : ∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ Dmax)
    (hDdivN : ∀ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ≤ Dmax)
    (hDdivU : ∀ u ∈ Finset.Icc 1 ((2 * N) ^ g₀), (u.divisors.card : ℝ) ≤ D_Ng) :
    let N_set := (Finset.Icc N (2 * N)).filter (fun n ↦ Squarefree n ∧ n % 420 = 1)
    let T_set := (Finset.Icc T (T + T / 8)).filter (fun t ↦ Squarefree t ∧ t % 210 = 1)
    let T_good := ((N_set ×ˢ T_set) ×ˢ Finset.Icc 1 M).filter (fun x ↦
      Nat.Coprime x.1.1 x.1.2 ∧ 210 ∣ x.2 ∧ x.1.2 ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2 ∧
      Squarefree ((x.1.1 ^ g₀ - x.2 ^ 2) / x.1.2 ^ 2))
    let W := ∑ n ∈ N_set, ∑ t ∈ T_set,
      if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0
    let PV := 3 * (A₀ : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Real.sqrt ((2 * N : ℕ) : ℝ) *
      (1 + Real.log ((2 * N : ℕ) : ℝ)) +
      2 * ((2 * N : ℕ) : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Dmax / (A₀ : ℝ)
    let MT := (M : ℝ) / (210 * (T : ℝ) ^ 2)
    ((64 : ℝ) / 81 - (1 : ℝ) / 5) * MT * W - (1 + 3 * (S₀ : ℝ)) * W -
      MT * ((((N : ℝ) / 420 + (S₀ : ℝ)) * (T_set.card : ℝ)) / 10 + (S₀ : ℝ) * PV) -
      (N_set.card : ℝ) * (T_set.card : ℝ) * Dmax ^ 2 * (MT / (S₀ : ℝ) + 1) -
      2 * (N_set.card : ℝ) * (T_set.card : ℝ) * Dmax * (MT / (S₀ : ℝ) + (Y : ℝ)) -
      (N_set.card : ℝ) * (((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2) *
        Dmax * D_Ng ≤ (T_good.card : ℝ) := by
  have hTall := card_sieveTAll_lower (g₀ := g₀) (N := N) hT1 hM1 hM_sq
  have hcov := card_sieveTAll_le_cover (N := N) (T := T) (S₀ := S₀) (Y := Y) hg₀3 hM1 hM_sq
  have hB1a := card_sieveB1a_upper (g₀ := g₀) (N := N) hT1 hM1 hM_sq hS₀
  have hB1b := card_sieveB1b_upper (g₀ := g₀) hg₀_odd hN3 hT1 hM1 hM_sq hA₀ hS₀ hDmax_nn hDdivT
  have hB2a := card_sieveB2a_upper (g₀ := g₀) hN3 hT1 hM1 hM_sq hS₀ hDmax_nn hDdivT hDdivN
  have hB2b := card_sieveB2b_upper (g₀ := g₀) (N := N) (Y := Y) hT1 hM1 hM_sq hS₀ hDmax_nn hDdivT
  have hB3 := card_sieveB3_upper hg₀3 hT1 hM1 hM_sq hS₀ hY hDmax_nn hDNg_nn hDdivN hDdivU
  have hmain : ((64 : ℝ) / 81 - (1 : ℝ) / 5) * sieveMT T M * sieveW g₀ N T -
      (1 + 3 * (S₀ : ℝ)) * sieveW g₀ N T -
      sieveMT T M * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((sieveTSet T).card : ℝ)) / 10 +
        (S₀ : ℝ) * sievePV N T A₀ Dmax) -
      ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax ^ 2 *
        (sieveMT T M / (S₀ : ℝ) + 1) -
      2 * ((sieveNSet N).card : ℝ) * ((sieveTSet T).card : ℝ) * Dmax *
        (sieveMT T M / (S₀ : ℝ) + (Y : ℝ)) -
      ((sieveNSet N).card : ℝ) * (((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2) *
        Dmax * D_Ng ≤ ((sieveTGood g₀ N T M).card : ℝ) := by linarith
  unfold sieveW sievePV sieveMT at hmain
  exact hmain

end TauCeti.SoundararajanOrder
