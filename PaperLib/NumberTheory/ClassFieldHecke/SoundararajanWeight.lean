module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanDouble

import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanOrder
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanJacobi
import Mathlib.Data.Nat.ModEq

/-!
# Bilinear Weight and Squarefree Density for Soundararajan Case 2

This module provides the finite combinatorial and analytic sieve bounds underlying Case 2
(`g = 2 * g₀`, `g₀ ≥ 3` odd) of Soundararajan's lower bound:
1. Interval congruence and squarefree density lower bounds (`card_Icc_modEq_interval_bounds`,
   `card_squarefree_Icc_modEq_lower`).
2. Bilinear weight `W` lower bound via double Jacobi sums (`card_W_lower_bound`).
3. Three-range prime-square sieve lower bound on `T_good` (`card_T_good_lower_bound`).
-/

public section

open scoped BigOperators

namespace TauCeti.SoundararajanOrder

/-! ### Part 1: Interval Congruence, Squarefree Density, and Divisibility Helpers -/

theorem dvd_sub_iff_mod_eq {a b d : ℕ} (hab : a ≤ b) (_hd : 1 ≤ d) :
    d ∣ b - a ↔ a % d = b % d := by
  constructor
  · rintro ⟨k, hk⟩
    have hb : b = a + d * k := by omega
    rw [hb, Nat.add_mul_mod_self_left]
  · intro hmod
    have ha := Nat.div_add_mod a d
    have hb := Nat.div_add_mod b d
    have hdiv : a / d ≤ b / d := Nat.div_le_div_right hab
    refine ⟨b / d - a / d, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

theorem coprime_420_or_210_of_prime_ge_11 {Q p : ℕ} (hQ : Q = 420 ∨ Q = 210)
    (hp : p.Prime) (hp11 : 11 ≤ p) : Nat.Coprime Q p := by
  refine (hp.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_).symm
  have h210 : p ∣ 420 := by
    rcases hQ with rfl | rfl
    · exact hdiv
    · exact dvd_mul_of_dvd_right hdiv 2
  have hfac : 420 = 2 * 2 * 3 * 5 * 7 := by norm_num
  rw [hfac] at h210
  rcases hp.dvd_mul.mp h210 with h1 | h7
  · rcases hp.dvd_mul.mp h1 with h2 | h5
    · rcases hp.dvd_mul.mp h2 with h3 | h3'
      · rcases hp.dvd_mul.mp h3 with h4 | h4'
        · have := Nat.le_of_dvd (by omega) h4; omega
        · have := Nat.le_of_dvd (by omega) h4'; omega
      · have := Nat.le_of_dvd (by omega) h3'; omega
    · have := Nat.le_of_dvd (by omega) h5; omega
  · have := Nat.le_of_dvd (by omega) h7; omega

theorem prime_ge_11_of_mod_eq_one {Q p n : ℕ} (hQ : Q = 420 ∨ Q = 210)
    (hn : n % Q = 1) (hp : p.Prime) (hpn : p ∣ n) : 11 ≤ p := by
  by_contra hlt
  have hp10 : p ≤ 10 := by omega
  have hp_dvd_Q : p ∣ Q := by
    have h210_dvd : 210 ∣ Q := by rcases hQ with rfl | rfl <;> norm_num
    refine dvd_trans ?_ h210_dvd
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have hp2 := hp.two_le
      interval_cases p <;> first | exact absurd hp (by decide) | omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num
  have hn_mod : n ≡ 1 [MOD Q] :=
    hn.trans (Nat.mod_eq_of_lt (by rcases hQ with rfl | rfl <;> omega)).symm
  have h1 : n % p = 1 % p := Nat.ModEq.of_dvd hp_dvd_Q hn_mod
  rw [Nat.mod_eq_zero_of_dvd hpn, Nat.mod_eq_of_lt hp.one_lt] at h1
  omega

theorem card_Icc_modEq_interval_bounds {L R Q r₀ : ℕ} (hLR : L ≤ R) (hQ : 1 ≤ Q)
    (hr₀ : r₀ < Q) :
    (R - L) / Q ≤ ((Finset.Icc L R).filter (fun n ↦ n % Q = r₀)).card ∧
      ((Finset.Icc L R).filter (fun n ↦ n % Q = r₀)).card ≤ (R - L) / Q + 1 := by
  constructor
  · let s := (r₀ + Q - L % Q) % Q
    have hs_lt : s < Q := Nat.mod_lt _ hQ
    have hLs_mod : (L + s) % Q = r₀ := by
      have hLmod : L % Q < Q := Nat.mod_lt _ hQ
      dsimp only [s]
      rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
      have h2 : L % Q + (r₀ + Q - L % Q) = r₀ + Q := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr₀]
    calc (R - L) / Q = (Finset.range ((R - L) / Q)).card := (Finset.card_range _).symm
      _ ≤ ((Finset.Icc L R).filter (fun n ↦ n % Q = r₀)).card := by
        refine Finset.card_le_card_of_injOn (fun k ↦ L + s + k * Q) ?_ ?_
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          have hk1 : (k + 1) * Q ≤ R - L :=
            (Nat.mul_le_mul_right Q hk).trans (Nat.div_mul_le_self (R - L) Q)
          have hmul : (k + 1) * Q = k * Q + Q := by ring
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_mul_mod_self_right, hLs_mod]
        · intro k₁ _ k₂ _ heq
          dsimp only at heq
          have : k₁ * Q = k₂ * Q := by omega
          exact Nat.eq_of_mul_eq_mul_right hQ this
  · calc ((Finset.Icc L R).filter (fun n ↦ n % Q = r₀)).card
        ≤ (Finset.range ((R - L) / Q + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun n ↦ (n - L) / Q) ?_ ?_
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
          · intro n₁ hn₁ n₂ hn₂ hq
            dsimp only at hq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
            have hmod : (n₁ - L) % Q = (n₂ - L) % Q := by
              have h1 : n₁ % Q = n₂ % Q := hn₁.2.trans hn₂.2.symm
              have h2 : (L + (n₁ - L)) % Q = (L + (n₂ - L)) % Q := by
                rwa [Nat.add_sub_cancel' hn₁.1.1, Nat.add_sub_cancel' hn₂.1.1]
              have hQ1 : L + (n₁ - L) ≡ L + (n₂ - L) [MOD Q] := h2
              exact Nat.ModEq.add_left_cancel' L hQ1
            have e1 := Nat.div_add_mod (n₁ - L) Q
            have e2 := Nat.div_add_mod (n₂ - L) Q
            rw [hq, hmod] at e1
            omega
      _ = (R - L) / Q + 1 := Finset.card_range _

private lemma card_Icc_modEq_dvd_le {L R Q m : ℕ} (hLR : L ≤ R) (hQ : 1 ≤ Q) (hm : 1 ≤ m)
    (hcop : Nat.Coprime Q m) (r₀ : ℕ) (hr₀ : r₀ < Q) :
    ((Finset.Icc L R).filter (fun n ↦ n % Q = r₀ ∧ m ∣ n)).card ≤ (R - L) / (Q * m) + 1 := by
  let r := (Nat.chineseRemainder hcop r₀ 0).val
  have hr_lt : r < Q * m := Nat.chineseRemainder_lt_mul hcop r₀ 0 (by omega) (by omega)
  have hsub : (Finset.Icc L R).filter (fun n ↦ n % Q = r₀ ∧ m ∣ n) ⊆
      (Finset.Icc L R).filter (fun n ↦ n % (Q * m) = r) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have h1 : n ≡ r [MOD Q] :=
      (hn.2.1.trans (Nat.mod_eq_of_lt hr₀).symm).trans
        (Nat.chineseRemainder hcop r₀ 0).property.1.symm
    have h2 : n ≡ r [MOD m] := by
      have hm0 : n ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr hn.2.2
      exact hm0.trans (Nat.chineseRemainder hcop r₀ 0).property.2.symm
    have hmul : n ≡ r [MOD Q * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    exact Eq.trans hmul (Nat.mod_eq_of_lt hr_lt)
  exact (Finset.card_le_card hsub).trans
    (card_Icc_modEq_interval_bounds hLR (Nat.mul_pos hQ hm) hr_lt).2

theorem card_Icc_modEq_dvd_prime_le {L R Q p : ℕ} (hLR : L ≤ R)
    (hQ : Q = 420 ∨ Q = 210) (hp : p.Prime) (hp11 : 11 ≤ p) :
    (((Finset.Icc L R).filter (fun n ↦ Squarefree n ∧ n % Q = 1 ∧ p ∣ n)).card : ℝ) ≤
      ((R - L : ℕ) : ℝ) / ((Q : ℝ) * (p : ℝ)) + 1 := by
  have hQpos : 1 ≤ Q := by rcases hQ with rfl | rfl <;> omega
  have h1Q : 1 < Q := by rcases hQ with rfl | rfl <;> omega
  have hcop : Nat.Coprime Q p := coprime_420_or_210_of_prime_ge_11 hQ hp hp11
  have hsub : (Finset.Icc L R).filter (fun n ↦ Squarefree n ∧ n % Q = 1 ∧ p ∣ n) ⊆
      (Finset.Icc L R).filter (fun n ↦ n % Q = 1 ∧ p ∣ n) := by
    intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩
  have hle : ((Finset.Icc L R).filter (fun n ↦ Squarefree n ∧ n % Q = 1 ∧ p ∣ n)).card ≤
      (R - L) / (Q * p) + 1 :=
    (Finset.card_le_card hsub).trans (card_Icc_modEq_dvd_le hLR hQpos hp.one_le hcop 1 h1Q)
  have hcast : (((Finset.Icc L R).filter
      (fun n ↦ Squarefree n ∧ n % Q = 1 ∧ p ∣ n)).card : ℝ) ≤
      (((R - L) / (Q * p) : ℕ) : ℝ) + 1 := by exact_mod_cast hle
  refine hcast.trans ?_
  gcongr
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (R - L) (Q * p)

theorem card_squarefree_Icc_modEq_lower {L R Q : ℕ} (hLR : L ≤ R)
    (hQ : Q = 420 ∨ Q = 210) :
    ((R - L : ℕ) : ℝ) / (Q : ℝ) * ((9 : ℝ) / 10) - 1 - Real.sqrt (R : ℝ) ≤
      (((Finset.Icc L R).filter (fun n ↦ Squarefree n ∧ n % Q = 1)).card : ℝ) := by
  have hQpos : 1 ≤ Q := by rcases hQ with rfl | rfl <;> omega
  have h1Q : 1 < Q := by rcases hQ with rfl | rfl <;> omega
  let S_all := (Finset.Icc L R).filter (fun n ↦ n % Q = 1)
  let S_sf := (Finset.Icc L R).filter (fun n ↦ Squarefree n ∧ n % Q = 1)
  let S_bad := S_all.filter (fun n ↦ ¬ Squarefree n)
  have hsplit : S_all.card = S_sf.card + S_bad.card := by
    have hsf_eq : S_sf = S_all.filter Squarefree := by
      ext n; simp only [S_sf, S_all, Finset.mem_filter]; tauto
    rw [hsf_eq, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1))]
    congr 1; ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hAll_lo : ((R - L : ℕ) : ℝ) / (Q : ℝ) - 1 ≤ (S_all.card : ℝ) := by
    have hnat : (R - L) / Q ≤ S_all.card := (card_Icc_modEq_interval_bounds hLR hQpos h1Q).1
    have hdiv : ((R - L : ℕ) : ℝ) / (Q : ℝ) - 1 ≤ (((R - L) / Q : ℕ) : ℝ) := by
      have hlt : R - L < ((R - L) / Q + 1) * Q := by
        have h1 := Nat.div_add_mod (R - L) Q
        have h2 := Nat.mod_lt (R - L) hQpos
        nlinarith
      have hltR : ((R - L : ℕ) : ℝ) < ((((R - L) / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by
        exact_mod_cast hlt
      have hQposR : (0 : ℝ) < (Q : ℝ) := by positivity
      linarith [(div_lt_iff₀ hQposR).mpr hltR]
    exact hdiv.trans (by exact_mod_cast hnat)
  let Pset := (Finset.Icc 11 (Nat.sqrt R)).filter Nat.Prime
  have hBad_sub : S_bad ⊆ Pset.biUnion (fun p ↦ S_all.filter (fun n ↦ p ^ 2 ∣ n)) := by
    intro n hn
    simp only [S_bad, S_all, Finset.mem_filter, Finset.mem_Icc] at hn
    have hnsf := hn.2
    rw [Nat.squarefree_iff_prime_squarefree] at hnsf; push Not at hnsf
    obtain ⟨p, hp, hpp⟩ := hnsf
    have hp2n : p ^ 2 ∣ n := by simpa [sq] using hpp
    have hp11 : 11 ≤ p :=
      prime_ge_11_of_mod_eq_one hQ hn.1.2 hp (dvd_trans (dvd_mul_right p p) hpp)
    have hn_pos : 1 ≤ n := by
      by_contra h0; have : n = 0 := by omega
      rw [this, Nat.zero_mod] at hn; omega
    have hp_le : p ≤ Nat.sqrt R :=
      Nat.le_sqrt.mpr ((Nat.le_of_dvd hn_pos hpp).trans hn.1.1.2)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp11, hp_le⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1.1, hn.1.2⟩, hp2n⟩⟩
  have hBad_le : (S_bad.card : ℝ) ≤
      ((R - L : ℕ) : ℝ) / (Q : ℝ) * ((1 : ℝ) / 10) + Real.sqrt (R : ℝ) := by
    have h1 : S_bad.card ≤ ∑ p ∈ Pset, (S_all.filter (fun n ↦ p ^ 2 ∣ n)).card :=
      (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    have h1R : (S_bad.card : ℝ) ≤ ∑ p ∈ Pset, ((S_all.filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) := by
      exact_mod_cast h1
    have hterm : ∀ p ∈ Pset, ((S_all.filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) ≤
        ((R - L : ℕ) : ℝ) / ((Q : ℝ) * (p : ℝ) ^ 2) + 1 := by
      intro p hp_mem
      have hp' := Finset.mem_filter.mp hp_mem
      have hp11 : 11 ≤ p := (Finset.mem_Icc.mp hp'.1).1
      have hp := hp'.2
      have hcop : Nat.Coprime Q (p ^ 2) :=
        (coprime_420_or_210_of_prime_ge_11 hQ hp hp11).pow_right 2
      have heq : S_all.filter (fun n ↦ p ^ 2 ∣ n) =
          (Finset.Icc L R).filter (fun n ↦ n % Q = 1 ∧ p ^ 2 ∣ n) := by
        ext n; simp only [S_all, Finset.mem_filter]; tauto
      rw [heq]
      have hle := card_Icc_modEq_dvd_le hLR hQpos (pow_pos hp.pos 2) hcop 1 h1Q
      have hcast : (((Finset.Icc L R).filter (fun n ↦ n % Q = 1 ∧ p ^ 2 ∣ n)).card : ℝ) ≤
          (((R - L) / (Q * p ^ 2) : ℕ) : ℝ) + 1 := by exact_mod_cast hle
      refine hcast.trans ?_
      gcongr
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (R - L) (Q * p ^ 2)
    have hPsub : Pset ⊆ Finset.Ioc 10 (Nat.sqrt R) := by
      intro p hp
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1)
      exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
    have hPcard : (Pset.card : ℝ) ≤ Real.sqrt (R : ℝ) := by
      have hc : Pset.card ≤ Nat.sqrt R :=
        (Finset.card_le_card hPsub).trans (by rw [Nat.card_Ioc]; omega)
      have hcR : (Pset.card : ℝ) ≤ (Nat.sqrt R : ℝ) := by exact_mod_cast hc
      refine hcR.trans ?_
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le R
    calc (S_bad.card : ℝ)
        ≤ ∑ p ∈ Pset, (((R - L : ℕ) : ℝ) / ((Q : ℝ) * (p : ℝ) ^ 2) + 1) :=
          h1R.trans (Finset.sum_le_sum hterm)
      _ = ((R - L : ℕ) : ℝ) / (Q : ℝ) *
            (∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) ^ 2)) + (Pset.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ ((R - L : ℕ) : ℝ) / (Q : ℝ) *
            (∑ a ∈ Finset.Ioc 10 (Nat.sqrt R), (1 : ℝ) / ((a : ℝ) ^ 2)) + Real.sqrt (R : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) hPcard
          exact Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ ↦ by positivity
      _ ≤ ((R - L : ℕ) : ℝ) / (Q : ℝ) * ((1 : ℝ) / 10) + Real.sqrt (R : ℝ) := by
          gcongr; exact sum_inv_sq_tail_le (by omega) (Nat.sqrt R)
  have hsplitR : (S_all.card : ℝ) = (S_sf.card : ℝ) + (S_bad.card : ℝ) := by exact_mod_cast hsplit
  linarith


/-! ### Part 3: Bilinear Weight `W` Lower Bound via Double Jacobi Sums -/

theorem card_W_lower_bound
    {g₀ N T A₀ S₀ : ℕ} {Dmax : ℝ}
    (hg₀_odd : Odd g₀) (hN3 : 3 ≤ N) (hT1 : 1 ≤ T) (hA₀ : 1 ≤ A₀) (hS₀ : 10 ≤ S₀)
    (hDmax_nn : 0 ≤ Dmax)
    (hDdiv : ∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ Dmax) :
    let N_set := (Finset.Icc N (2 * N)).filter (fun n ↦ Squarefree n ∧ n % 420 = 1)
    let T_set := (Finset.Icc T (T + T / 8)).filter (fun t ↦ Squarefree t ∧ t % 210 = 1)
    let PV := 3 * (A₀ : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Real.sqrt ((2 * N : ℕ) : ℝ) *
      (1 + Real.log ((2 * N : ℕ) : ℝ)) +
      2 * ((2 * N : ℕ) : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Dmax / (A₀ : ℝ)
    let W := ∑ n ∈ N_set, ∑ t ∈ T_set,
      if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0
    (N_set.card : ℝ) * (T_set.card : ℝ) -
      (((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ)) / 10) -
      (1 + (S₀ : ℝ)) * PV -
      4 * (N : ℝ) * (T : ℝ) * Dmax / (S₀ : ℝ) ≤ W := by
  intro N_set T_set PV W
  have hT2_le : ((T + T / 8 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
    have : T + T / 8 ≤ 2 * T := by omega
    exact_mod_cast this
  have hT_odd : ∀ t ∈ T_set, Odd t := by
    intro t ht
    have hm := (Finset.mem_filter.mp ht).2.2
    have h2 : t % 2 = 1 % 2 := Nat.ModEq.of_dvd (by norm_num : 2 ∣ 210)
      (hm.trans (by norm_num : 1 = 1 % 210))
    exact Nat.odd_iff.mpr h2
  have hT_sf : ∀ t ∈ T_set, Squarefree t := fun t ht ↦ (Finset.mem_filter.mp ht).2.1
  -- Full double sum `S_full = ∑ n ∈ N_set, ∑ t ∈ T_set, ∑ d ∈ t.divisors, jacobiSym n d`
  let S_full : ℝ := ∑ n ∈ N_set, ∑ t ∈ T_set, ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)
  let S_ncop : ℝ := ∑ n ∈ N_set, ∑ t ∈ T_set,
    if ¬ Nat.Coprime n t then ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) else 0
  have hW_eq : W = S_full - S_ncop := by
    have hadd : W + S_ncop = S_full := by
      dsimp only [W, S_ncop, S_full]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      by_cases hcop : Nat.Coprime n t
      · rw [ite_eq_left hcop, ite_eq_right (not_not.mpr hcop), add_zero]
        rw [card_sqRootsModSq_eq_sum_jacobi (hT_odd t ht) (hT_sf t ht) (hcop.pow_left g₀)]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [jacobiSym_pow_odd n d hg₀_odd]
      · simp [hcop]
    linarith
  -- Helper: coprimality conditions for `abs_double_sum_jacobi_le`
  have hcop_420_T : ∀ (p_t : ℕ) (t : ℕ),
      t ∈ (Finset.Icc T (T + T / 8)).filter (fun t ↦ Squarefree t ∧ t % 210 = 1 % 210 ∧ p_t ∣ t) →
      Nat.Coprime 420 t := by
    intro _ t ht
    have hm : t % 210 = 1 := (Finset.mem_filter.mp ht).2.2.1
    have hcop210 : Nat.Coprime 210 t := by
      rw [Nat.Coprime, Nat.gcd_rec, hm]; norm_num
    have h420 : 420 = 2 * 210 := by norm_num
    rw [h420]
    exact (hcop210.coprime_dvd_left (by norm_num : 2 ∣ 210)).mul_left hcop210
  have hcop_210_N : ∀ (p_n : ℕ) (n : ℕ),
      n ∈ (Finset.Icc N (2 * N)).filter (fun n ↦ Squarefree n ∧ n % 420 = 1 % 420 ∧ p_n ∣ n) →
      Nat.Coprime 210 n := by
    intro _ n hn
    have hm : n % 420 = 1 := (Finset.mem_filter.mp hn).2.2.1
    have hcop420 : Nat.Coprime 420 n := by
      rw [Nat.Coprime, Nat.gcd_rec, hm]; norm_num
    exact hcop420.coprime_dvd_left (by norm_num : 210 ∣ 420)
  -- Lower bound on `S_full` using `abs_double_sum_jacobi_le` with `p_n = p_t = 1`
  have hS_full_lo : (N_set.card : ℝ) * (T_set.card : ℝ) - PV ≤ S_full := by
    have hdecomp : S_full = (N_set.card : ℝ) * (T_set.card : ℝ) +
        ∑ n ∈ N_set, ∑ t ∈ T_set, ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ) := by
      have hterm : ∀ n ∈ N_set, ∀ t ∈ T_set,
          ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) =
            1 + ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ) := by
        intro n _ t ht
        have h1mem : 1 ∈ t.divisors := Nat.one_mem_divisors.mpr (hT_sf t ht).ne_zero
        rw [← Finset.add_sum_erase _ _ h1mem, jacobiSym.one_right]; simp
      calc S_full
          = ∑ n ∈ N_set, ∑ t ∈ T_set,
              (1 + ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ)) := by
            refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun t ht ↦ hterm n hn t ht
        _ = (∑ _n ∈ N_set, ∑ _t ∈ T_set, (1 : ℝ)) +
              ∑ n ∈ N_set, ∑ t ∈ T_set, ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ) := by
            simp only [Finset.sum_add_distrib]
        _ = (N_set.card : ℝ) * (T_set.card : ℝ) + _ := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hPV1 : |∑ n ∈ N_set, ∑ t ∈ T_set,
        ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ)| ≤ PV := by
      have hN_eq : N_set = (Finset.Icc N (2 * N)).filter
          (fun n ↦ Squarefree n ∧ n % 420 = 1 % 420 ∧ 1 ∣ n) := by
        ext n; simp [N_set]
      have hT_eq : T_set = (Finset.Icc T (T + T / 8)).filter
          (fun t ↦ Squarefree t ∧ t % 210 = 1 % 210 ∧ 1 ∣ t) := by
        ext t; simp [T_set]
      rw [hN_eq, hT_eq]
      exact PaperLib.NumberTheory.ClassFieldHecke.abs_double_sum_jacobi_le
        hN3 (by omega) hT1 (by omega)
        (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
        le_rfl le_rfl hA₀ hDdiv (hcop_420_T 1) (hcop_210_N 1)
    linarith [neg_abs_le (∑ n ∈ N_set, ∑ t ∈ T_set,
      ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ))]
  -- Upper bound on `S_ncop` by summing over primes `p ≥ 11` dividing `gcd(n, t)`
  let P_sm := (Finset.Icc 11 S₀).filter Nat.Prime
  let P_lg := (Finset.Ioc S₀ (min (2 * N) (T + T / 8))).filter Nat.Prime
  have hS_ncop_le : S_ncop ≤
      (∑ p ∈ P_sm, ∑ n ∈ N_set.filter (fun n ↦ p ∣ n), ∑ t ∈ T_set.filter (fun t ↦ p ∣ t),
        ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)) +
      (∑ p ∈ P_lg, ∑ n ∈ N_set.filter (fun n ↦ p ∣ n), ∑ t ∈ T_set.filter (fun t ↦ p ∣ t),
        ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)) := by
    have hPdisj : Disjoint P_sm P_lg := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [← Finset.sum_union hPdisj]
    have hswap : ∑ p ∈ P_sm ∪ P_lg, ∑ n ∈ N_set.filter (fun n ↦ p ∣ n),
          ∑ t ∈ T_set.filter (fun t ↦ p ∣ t), ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) =
        ∑ n ∈ N_set, ∑ t ∈ T_set,
          ((P_sm ∪ P_lg).filter (fun p ↦ p ∣ n ∧ p ∣ t)).card *
            ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) := by
      have h1 : ∀ p ∈ P_sm ∪ P_lg,
          ∑ n ∈ N_set.filter (fun n ↦ p ∣ n), ∑ t ∈ T_set.filter (fun t ↦ p ∣ t),
            ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) =
          ∑ n ∈ N_set, ∑ t ∈ T_set,
            if p ∣ n ∧ p ∣ t then ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) else 0 := by
        intro p _
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hpn : p ∣ n
        · rw [ite_eq_left hpn, Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ ↦ by simp [hpn]
        · rw [ite_eq_right hpn]; symm
          exact Finset.sum_eq_zero fun t _ ↦ by simp [hpn]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun t ht ↦ ?_
    have hnn : 0 ≤ ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) :=
      sum_jacobiSym_divisors_nonneg n (hT_odd t ht) (hT_sf t ht)
    by_cases hcop : Nat.Coprime n t
    · rw [ite_eq_right (not_not.mpr hcop)]
      exact mul_nonneg (Nat.cast_nonneg _) hnn
    · rw [ite_eq_left hcop]
      have h1le : (1 : ℝ) ≤ (((P_sm ∪ P_lg).filter (fun p ↦ p ∣ n ∧ p ∣ t)).card : ℝ) := by
        have hg_ne1 : Nat.gcd n t ≠ 1 := hcop
        have hn_mem := Finset.mem_filter.mp hn
        have ht_mem := Finset.mem_filter.mp ht
        have hg_pos : 0 < Nat.gcd n t := Nat.gcd_pos_of_pos_left t (by
          have := (Finset.mem_Icc.mp hn_mem.1).1; omega)
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd n t ≠ 1)
        have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left n t)
        have hpt : p ∣ t := dvd_trans hpg (Nat.gcd_dvd_right n t)
        have hp11 : 11 ≤ p := prime_ge_11_of_mod_eq_one (Or.inl rfl) hn_mem.2.2 hp hpn
        have hp_le_n : p ≤ 2 * N :=
          (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hn_mem.1).1; omega) hpn).trans
            (Finset.mem_Icc.mp hn_mem.1).2
        have hp_le_t : p ≤ T + T / 8 :=
          (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp ht_mem.1).1; omega) hpt).trans
            (Finset.mem_Icc.mp ht_mem.1).2
        have hpmem : p ∈ (P_sm ∪ P_lg).filter (fun p ↦ p ∣ n ∧ p ∣ t) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hpn, hpt⟩
          by_cases hleS : p ≤ S₀
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp11, hleS⟩, hp⟩)
          · exact Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_Ioc.mpr ⟨by omega, le_min hp_le_n hp_le_t⟩, hp⟩)
        exact_mod_cast Finset.card_pos.mpr ⟨p, hpmem⟩
      calc ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)
          = 1 * ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h1le hnn
  -- Bound the small prime piece `P_sm` using `abs_double_sum_jacobi_le` with `p_n = p_t = p`
  have hPsm_le : ∑ p ∈ P_sm, ∑ n ∈ N_set.filter (fun n ↦ p ∣ n),
        ∑ t ∈ T_set.filter (fun t ↦ p ∣ t), ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) ≤
      (((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ)) / 10) +
        (S₀ : ℝ) * PV := by
    have hterm_p : ∀ p ∈ P_sm,
        ∑ n ∈ N_set.filter (fun n ↦ p ∣ n), ∑ t ∈ T_set.filter (fun t ↦ p ∣ t),
          ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) ≤
        (((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ))) /
          ((p : ℝ) ^ 2) + PV := by
      intro p hp_mem
      have hp' := Finset.mem_filter.mp hp_mem
      have hpIcc := Finset.mem_Icc.mp hp'.1
      have hp := hp'.2
      let Np := N_set.filter (fun n ↦ p ∣ n)
      let Tp := T_set.filter (fun t ↦ p ∣ t)
      have hdecomp : ∑ n ∈ Np, ∑ t ∈ Tp, ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) =
          (Np.card : ℝ) * (Tp.card : ℝ) +
          ∑ n ∈ Np, ∑ t ∈ Tp, ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ) := by
        have h1 : ∀ n ∈ Np, ∀ t ∈ Tp,
            ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) =
              1 + ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ) := by
          intro n _ t ht
          have ht' := (Finset.mem_filter.mp ht).1
          have h1mem : 1 ∈ t.divisors := Nat.one_mem_divisors.mpr (hT_sf t ht').ne_zero
          rw [← Finset.add_sum_erase _ _ h1mem, jacobiSym.one_right]; simp
        calc ∑ n ∈ Np, ∑ t ∈ Tp, ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)
            = ∑ n ∈ Np, ∑ t ∈ Tp,
                (1 + ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ)) :=
              Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun t ht ↦ h1 n hn t ht
          _ = (Np.card : ℝ) * (Tp.card : ℝ) + _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hPVp : |∑ n ∈ Np, ∑ t ∈ Tp,
          ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ)| ≤ PV := by
        have hNp_eq : Np = (Finset.Icc N (2 * N)).filter
            (fun n ↦ Squarefree n ∧ n % 420 = 1 % 420 ∧ p ∣ n) := by
          ext n; simp only [Np, N_set, Finset.mem_filter]; tauto
        have hTp_eq : Tp = (Finset.Icc T (T + T / 8)).filter
            (fun t ↦ Squarefree t ∧ t % 210 = 1 % 210 ∧ p ∣ t) := by
          ext t; simp only [Tp, T_set, Finset.mem_filter]; tauto
        rw [hNp_eq, hTp_eq]
        exact PaperLib.NumberTheory.ClassFieldHecke.abs_double_sum_jacobi_le
          hN3 (by omega) hT1 (by omega)
          (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
          hp.one_le hp.one_le hA₀ hDdiv (hcop_420_T p) (hcop_210_N p)
      have hNp_le : (Np.card : ℝ) ≤ ((N : ℝ) / 420 + (S₀ : ℝ)) / (p : ℝ) := by
        have h1 : (Np.card : ℝ) ≤ ((2 * N - N : ℕ) : ℝ) / ((420 : ℝ) * (p : ℝ)) + 1 := by
          have heq : Np = (Finset.Icc N (2 * N)).filter
              (fun n ↦ Squarefree n ∧ n % 420 = 1 ∧ p ∣ n) := by
            ext n; simp only [Np, N_set, Finset.mem_filter]; tauto
          rw [heq]
          exact card_Icc_modEq_dvd_prime_le (by omega) (Or.inl rfl) hp hpIcc.1
        have h2 : 2 * N - N = N := by omega
        rw [h2] at h1
        have hp_le_S : (p : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hpIcc.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        refine h1.trans ?_
        rw [add_div, div_div]
        have : (1 : ℝ) ≤ (S₀ : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hp_le_S
        linarith
      have hTp_le : (Tp.card : ℝ) ≤ (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ)) / (p : ℝ) := by
        have h1 : (Tp.card : ℝ) ≤
            ((T + T / 8 - T : ℕ) : ℝ) / ((210 : ℝ) * (p : ℝ)) + 1 := by
          have heq : Tp = (Finset.Icc T (T + T / 8)).filter
              (fun t ↦ Squarefree t ∧ t % 210 = 1 ∧ p ∣ t) := by
            ext t; simp only [Tp, T_set, Finset.mem_filter]; tauto
          rw [heq]
          exact card_Icc_modEq_dvd_prime_le (by omega) (Or.inr rfl) hp hpIcc.1
        have h2 : T + T / 8 - T = T / 8 := by omega
        rw [h2] at h1
        have hp_le_S : (p : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hpIcc.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        refine h1.trans ?_
        rw [add_div, div_div]
        have : (1 : ℝ) ≤ (S₀ : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hp_le_S
        linarith
      have hprod : (Np.card : ℝ) * (Tp.card : ℝ) ≤
          (((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ))) / ((p : ℝ) ^ 2) := by
        calc (Np.card : ℝ) * (Tp.card : ℝ)
            ≤ (((N : ℝ) / 420 + (S₀ : ℝ)) / (p : ℝ)) *
                ((((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ)) / (p : ℝ)) :=
              mul_le_mul hNp_le hTp_le (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      have hle_abs := le_abs_self (∑ n ∈ Np, ∑ t ∈ Tp,
        ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ))
      linarith
    have hPsm_sub : P_sm ⊆ Finset.Ioc 10 S₀ := fun p hp ↦ by
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨by omega, h.2⟩
    have hPsm_card : (P_sm.card : ℝ) ≤ (S₀ : ℝ) := by
      have : P_sm.card ≤ S₀ := (Finset.card_le_card hPsm_sub).trans (by rw [Nat.card_Ioc]; omega)
      exact_mod_cast this
    have hPV_nn : 0 ≤ PV := by
      have hlog : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
      positivity
    calc ∑ p ∈ P_sm, ∑ n ∈ N_set.filter (fun n ↦ p ∣ n),
            ∑ t ∈ T_set.filter (fun t ↦ p ∣ t), ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)
        ≤ ∑ p ∈ P_sm,
            ((((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ))) /
              ((p : ℝ) ^ 2) + PV) := Finset.sum_le_sum hterm_p
      _ = (((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ))) *
            (∑ p ∈ P_sm, (1 : ℝ) / ((p : ℝ) ^ 2)) + (P_sm.card : ℝ) * PV := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ (((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ))) *
            (∑ a ∈ Finset.Ioc 10 S₀, (1 : ℝ) / ((a : ℝ) ^ 2)) + (S₀ : ℝ) * PV := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_le_mul_of_nonneg_right hPsm_card hPV_nn)
          exact Finset.sum_le_sum_of_subset_of_nonneg hPsm_sub fun _ _ _ ↦ by positivity
      _ ≤ (((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ))) * ((1 : ℝ) / 10) +
            (S₀ : ℝ) * PV := by
          gcongr; exact sum_inv_sq_tail_le (by omega) S₀
      _ = _ := by ring
  -- Bound the large prime piece `P_lg` trivially via `(2N / p) * (2T / p) * Dmax`
  have hPlg_le : ∑ p ∈ P_lg, ∑ n ∈ N_set.filter (fun n ↦ p ∣ n),
        ∑ t ∈ T_set.filter (fun t ↦ p ∣ t), ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) ≤
      4 * (N : ℝ) * (T : ℝ) * Dmax / (S₀ : ℝ) := by
    have hterm_p : ∀ p ∈ P_lg,
        ∑ n ∈ N_set.filter (fun n ↦ p ∣ n), ∑ t ∈ T_set.filter (fun t ↦ p ∣ t),
          ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) ≤
        4 * (N : ℝ) * (T : ℝ) * Dmax / ((p : ℝ) ^ 2) := by
      intro p hp_mem
      have hpIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1
      have hp_pos : 1 ≤ p := by omega
      have hNp : ((N_set.filter (fun n ↦ p ∣ n)).card : ℝ) ≤ (2 * (N : ℝ)) / (p : ℝ) := by
        have hsub : N_set.filter (fun n ↦ p ∣ n) ⊆
            (Finset.Icc 1 (2 * N / p)).image (fun k ↦ p * k) := by
          intro n hn
          simp only [N_set, Finset.mem_filter, Finset.mem_Icc] at hn
          obtain ⟨k, rfl⟩ := hn.2
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
            ⟨by nlinarith, (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)⟩, rfl⟩
        have hle : (N_set.filter (fun n ↦ p ∣ n)).card ≤ 2 * N / p :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hcast : ((N_set.filter (fun n ↦ p ∣ n)).card : ℝ) ≤ ((2 * N / p : ℕ) : ℝ) := by
          exact_mod_cast hle
        refine hcast.trans ?_
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 * N) p
      have hTp : ((T_set.filter (fun t ↦ p ∣ t)).card : ℝ) ≤ (2 * (T : ℝ)) / (p : ℝ) := by
        have hsub : T_set.filter (fun t ↦ p ∣ t) ⊆
            (Finset.Icc 1 ((T + T / 8) / p)).image (fun k ↦ p * k) := by
          intro t ht
          simp only [T_set, Finset.mem_filter, Finset.mem_Icc] at ht
          obtain ⟨k, rfl⟩ := ht.2
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
            ⟨by nlinarith, (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)⟩, rfl⟩
        have hle : (T_set.filter (fun t ↦ p ∣ t)).card ≤ (T + T / 8) / p :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hcast : ((T_set.filter (fun t ↦ p ∣ t)).card : ℝ) ≤
            (((T + T / 8) / p : ℕ) : ℝ) := by exact_mod_cast hle
        refine hcast.trans ?_
        rw [le_div_iff₀ (by positivity)]
        have h1 : (((T + T / 8) / p : ℕ) : ℝ) * (p : ℝ) ≤ ((T + T / 8 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (T + T / 8) p
        exact h1.trans hT2_le
      have hinner : ∀ n ∈ N_set.filter (fun n ↦ p ∣ n), ∀ t ∈ T_set.filter (fun t ↦ p ∣ t),
          ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ) ≤ Dmax := by
        intro n _ t ht
        have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        calc ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)
            ≤ ∑ _d ∈ t.divisors, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
          _ = (t.divisors.card : ℝ) := by simp
          _ ≤ Dmax := hDdiv t (Finset.mem_Icc.mpr ⟨by omega, htIcc.2⟩)
      calc ∑ n ∈ N_set.filter (fun n ↦ p ∣ n), ∑ t ∈ T_set.filter (fun t ↦ p ∣ t),
              ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)
          ≤ ∑ _n ∈ N_set.filter (fun n ↦ p ∣ n), ∑ _t ∈ T_set.filter (fun t ↦ p ∣ t), Dmax :=
            Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun t ht ↦ hinner n hn t ht
        _ = ((N_set.filter (fun n ↦ p ∣ n)).card : ℝ) *
              ((T_set.filter (fun t ↦ p ∣ t)).card : ℝ) * Dmax := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ((2 * (N : ℝ)) / (p : ℝ)) * ((2 * (T : ℝ)) / (p : ℝ)) * Dmax := by
            gcongr
        _ = 4 * (N : ℝ) * (T : ℝ) * Dmax / ((p : ℝ) ^ 2) := by ring
    calc ∑ p ∈ P_lg, ∑ n ∈ N_set.filter (fun n ↦ p ∣ n),
            ∑ t ∈ T_set.filter (fun t ↦ p ∣ t), ∑ d ∈ t.divisors, (jacobiSym (n : ℤ) d : ℝ)
        ≤ ∑ p ∈ P_lg, (4 * (N : ℝ) * (T : ℝ) * Dmax / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm_p
      _ = 4 * (N : ℝ) * (T : ℝ) * Dmax * ∑ p ∈ P_lg, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ 4 * (N : ℝ) * (T : ℝ) * Dmax *
            ∑ a ∈ Finset.Ioc S₀ (min (2 * N) (T + T / 8)), (1 : ℝ) / ((a : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ ≤ 4 * (N : ℝ) * (T : ℝ) * Dmax * (1 / (S₀ : ℝ)) := by
          gcongr; exact sum_inv_sq_tail_le (by omega) _
      _ = 4 * (N : ℝ) * (T : ℝ) * Dmax / (S₀ : ℝ) := by ring
  linarith

end TauCeti.SoundararajanOrder
