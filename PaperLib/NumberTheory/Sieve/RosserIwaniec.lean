/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Sieve.LinearSieveDensity
public import PaperLib.NumberTheory.Sieve.LinearSieveFunctions

import PaperLib.NumberTheory.Sieve.LinearSieveIntegrals

/-!
# Rosser–Iwaniec Linear Sieve and Uniform Jurkat–Richert Bounds

This module proves the uniform Rosser–Iwaniec / Jurkat–Richert linear sieve upper and lower
bounds in terms of `Nat.linearSieveF` and `Nat.linearSievef` for multiplicative sieve densities
`Nat.IsRosserIwaniecDensity` and sifted interval / `BoundingSieve` sums, unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.NumberTheory.Sieve.exists_sum_divisors_linearSieveWeight_true_mul_le`,
  `PaperLib.NumberTheory.Sieve.exists_le_sum_divisors_linearSieveWeight_false_mul`: uniform
  Rosser–Iwaniec / Jurkat–Richert main-term bounds for linear sieve weights $\lambda^\pm(P, D; d)$
  when $D = z^s$.
- `PaperLib.NumberTheory.Sieve.exists_siftedSum_Icc_le_linearSieve_upper`,
  `PaperLib.NumberTheory.Sieve.exists_linearSieve_lower_le_siftedSum_Icc`: uniform linear sieve
  upper and lower bounds on sifted interval sums over $[M, N] \cap \mathbb{N}$.
- `PaperLib.NumberTheory.Sieve.exists_siftedSum_le_linearSieve_upper`,
  `PaperLib.NumberTheory.Sieve.exists_linearSieve_lower_le_siftedSum`: uniform linear sieve upper
  and lower bounds on `BoundingSieve.siftedSum`.

## References

* W. B. Jurkat and H.-E. Richert, *An improvement of Selberg's sieve method. I* (1965), Acta
  Arithmetica 11, 217-240.
* H. Iwaniec, *Rosser's sieve* (1980), Acta Arithmetica 36, 171-202.
* H. Halberstam and H.-E. Richert, *Sieve Methods* (1974), London Mathematical Society Monographs 4,
  Ch. 8.
* J. Friedlander and H. Iwaniec, *Opera de Cribro* (2010), American Mathematical Society Colloquium
  Publications 57, Ch. 11-12, ISBN 978-0-8218-4970-5.

## Tags

sieve theory, linear sieve, Rosser-Iwaniec sieve, Jurkat-Richert theorem, Buchstab identity
-/

public section

open Finset Real Set

namespace PaperLib.NumberTheory.Sieve

open _root_.Nat

/-! ### Elementary Parameter, Power, and Prime-Factor Helpers -/

private lemma rpow_one_sixth_le_of_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ 6) :
    x ^ (1 / 6 : ℝ) ≤ c := by
  calc x ^ (1 / 6 : ℝ) ≤ (c ^ 6) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
    _ = c := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

private lemma rpow_div_sub_one_antitoneOn :
    AntitoneOn (fun t : ℝ ↦ (t / (t - 1)) ^ (1 / 6 : ℝ)) (Ioi 1) := fun a ha b hb hab ↦ by
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  refine Real.rpow_le_rpow (div_nonneg (by linarith [hb.out]) hb1.le) ?_ (by norm_num)
  rw [div_le_div_iff₀ hb1 ha1]
  nlinarith

private lemma eta_coeff_le {η ε s : ℝ} (hε : 0 < ε) (hs : 2 ≤ s) (hη_small : η ≤ 1 / 10000)
    (hη_le : η ≤ ε / 100) : (1 + η) * ((ε / 1000) / s) + η ≤ (12 / 1000) * ε := by
  have hds : (ε / 1000) / s ≤ ε / 1000 := _root_.div_le_self (by positivity) (by linarith)
  have hη_mul : η * ((ε / 1000) / s) ≤ (1 / 10000) * (ε / 1000) :=
    mul_le_mul hη_small hds (by positivity) (by norm_num)
  linarith

private lemma qp_primeFactors_card_le {Q p n : ℕ} (hcard : Q.primeFactors.card ≤ n + 1)
    (hpQ : p ∈ Q.primeFactors) : (∏ q ∈ Q.primeFactors with q < p, q).primeFactors.card ≤ n := by
  have hpf : (∏ q ∈ Q.primeFactors with q < p, q).primeFactors = Q.primeFactors.filter (· < p) :=
    Nat.primeFactors_prod fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hsub_ne : Q.primeFactors.filter (· < p) ⊂ Q.primeFactors :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ by
      have hp_lt : p ∈ Q.primeFactors.filter (· < p) := h.symm ▸ hpQ
      exact lt_irrefl p (Finset.mem_filter.mp hp_lt).2⟩
  rw [hpf]
  exact Nat.le_of_lt_succ ((Finset.card_lt_card hsub_ne).trans_le hcard)

private lemma cond_z_le_s {L w z s u₀ : ℝ} (hz : 2 ≤ z) (hzw : z ≤ w) (hsu₀ : u₀ ≤ s)
    (hu₀_cond : 20 * Real.log ((1 + L / Real.log 2) * (Real.log w / Real.log 2)) + 10 ≤ u₀)
    (hL : 0 ≤ L) : 20 * Real.log ((1 + L / Real.log 2) * (Real.log z / Real.log 2)) + 10 ≤ s := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hle : Real.log ((1 + L / Real.log 2) * (Real.log z / Real.log 2)) ≤
      Real.log ((1 + L / Real.log 2) * (Real.log w / Real.log 2)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hzw) hlog2.le) (by positivity))
  linarith

private lemma rpow_log_div_prime_eq {D : ℝ} {p : ℕ} (hD : 2 ≤ D) (hp2 : 2 ≤ (p : ℝ))
    (hp2D : (p : ℝ) ^ 2 < D) :
    (Real.log (D / (p : ℝ))) ^ (-(1 / 6 : ℝ)) = (Real.log D) ^ (-(1 / 6 : ℝ)) *
      ((Real.log D / Real.log (p : ℝ)) / (Real.log D / Real.log (p : ℝ) - 1)) ^ (1 / 6 : ℝ) := by
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have h2 : 2 * Real.log (p : ℝ) < Real.log D := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hp2D
  have hsub : 0 < Real.log D / Real.log (p : ℝ) - 1 := by
    rw [sub_pos, one_lt_div hlogp]; linarith
  have hrat : Real.log (D / (p : ℝ)) = Real.log D *
      ((Real.log D / Real.log (p : ℝ) - 1) / (Real.log D / Real.log (p : ℝ))) := by
    rw [Real.log_div (by linarith) (by linarith)]; field_simp [hlogp.ne', hlogD.ne']
  rw [hrat, Real.mul_rpow hlogD.le (by positivity),
    Real.rpow_neg (div_nonneg hsub.le (by positivity)),
    ← Real.inv_rpow (div_nonneg hsub.le (by positivity)), inv_div]

private lemma rpow_div_log_le_self {z D : ℝ} (hz : 2 ≤ z) (hD : 2 ≤ D) :
    z ^ (Real.log D / Real.log z) ≤ D := by
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith only [hz])
  rw [Real.rpow_def_of_pos (by linarith only [hz]), mul_div_cancel₀ _ hlogz.ne',
    Real.exp_log (by linarith only [hD] : 0 < D)]

private lemma exp_six_sub_three_halves_le {s u₀ ε : ℝ} (hu₀_ge : 1 ≤ u₀) (hsu₀ : u₀ ≤ s)
    (hexp_mul : Real.exp (6 - 1 / 2 * u₀) * u₀ ≤ ε) :
    Real.exp (6 - 3 / 2 * s) ≤ ε * Real.exp (-s) := by
  rw [show (6 - 3 / 2 * s : ℝ) = (6 - 1 / 2 * s) + (-s) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (by linarith only [hsu₀] : 6 - 1 / 2 * s ≤ 6 - 1 / 2 * u₀)).trans
      ((le_mul_of_one_le_right (Real.exp_pos _).le (by linarith only [hu₀_ge] : 1 ≤ u₀)).trans
        hexp_mul))
    (Real.exp_pos _).le

private lemma prime_pow_lt_of_le_div_log {z D : ℝ} {p k : ℕ} (hk : 1 ≤ k) (hz : 2 ≤ z)
    (hp2 : (2 : ℝ) ≤ p) (hpz : (p : ℝ) < z) (hD : 2 ≤ D)
    (hks : (k : ℝ) ≤ Real.log D / Real.log z) : (p : ℝ) ^ k < D := by
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith only [hz])
  have hkD : (k : ℝ) * Real.log (p : ℝ) < Real.log D := by
    have hkz := (le_div_iff₀ hlogz).mp hks
    have hlp := Real.log_lt_log (by linarith only [hp2]) hpz
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    nlinarith
  rw [← Real.exp_log (by linarith only [hD] : 0 < D),
    ← Real.exp_log (by positivity : 0 < (p : ℝ) ^ k), Real.log_pow]
  exact Real.exp_lt_exp.mpr hkD

private lemma qp_ind_setup {n Q p : ℕ} {g : ℕ → ℝ} {L w z D : ℝ}
    (hcard : Q.primeFactors.card ≤ n + 1) (hQ : Squarefree Q)
    (hri : IsRosserIwaniecDensity Q g L) (hw2 : 2 ≤ w) (hpQ : p ∈ Q.primeFactors)
    (hpw : w ≤ (p : ℝ)) (hpz : ∀ q ∈ Q.primeFactors, (q : ℝ) < z) (hD : 2 ≤ D)
    (hz : 2 ≤ z) (hs2 : 2 ≤ Real.log D / Real.log z) :
    let Qp := ∏ q ∈ Q.primeFactors with q < p, q
    let tp := Real.log D / Real.log (p : ℝ)
    (2 : ℝ) ≤ p ∧ 0 < Real.log (p : ℝ) ∧ Real.log D / Real.log z ≤ tp ∧
      (p : ℝ) ^ 2 < D ∧ 2 ≤ D / (p : ℝ) ∧ Qp ∣ Q ∧
      Qp.primeFactors = Q.primeFactors.filter (· < p) ∧ Qp.primeFactors.card ≤ n ∧
      Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = tp - 1 ∧
      IsRosserIwaniecDensity Qp g L ∧ (∀ q ∈ Qp.primeFactors, (q : ℝ) < p) := by
  intro Qp tp
  have hp2 : (2 : ℝ) ≤ p := hw2.trans hpw
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith only [hD])
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2])
  have htp_ge : Real.log D / Real.log z ≤ tp := div_le_div_of_nonneg_left hlogD.le hlogp
    (Real.log_le_log (by linarith only [hp2]) (hpz p hpQ).le)
  have hp2D : (p : ℝ) ^ 2 < D :=
    prime_pow_lt_of_le_div_log (by decide) hz hp2 (hpz p hpQ) hD (by exact_mod_cast hs2)
  have hDp2 : 2 ≤ D / (p : ℝ) := (le_div_iff₀ (by linarith only [hp2])).mpr <| calc
    2 * (p : ℝ) ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hp2 (by linarith only [hp2])
    _ = (p : ℝ) ^ 2 := (sq _).symm
    _ ≤ D := hp2D.le
  have hQp_dvd : Qp ∣ Q := (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_of_squarefree hQ).dvd
  have hQp_pf : Qp.primeFactors = Q.primeFactors.filter (· < p) :=
    Nat.primeFactors_prod fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hQp_card : Qp.primeFactors.card ≤ n := qp_primeFactors_card_le hcard hpQ
  have hsp : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = tp - 1 := by
    rw [Real.log_div (by linarith only [hD]) (by linarith only [hp2]), sub_div, div_self hlogp.ne']
  have hpq : ∀ q ∈ Qp.primeFactors, (q : ℝ) < p := fun q hq ↦ by
    have hq' : q ∈ Q.primeFactors.filter (· < p) := hQp_pf ▸ hq
    exact Nat.cast_lt.mpr (Finset.mem_filter.mp hq').2
  exact ⟨hp2, hlogp, htp_ge, hp2D, hDp2, hQp_dvd, hQp_pf, hQp_card, hsp,
    hri.mono_dvd hQp_dvd hQ.ne_zero, hpq⟩

private lemma sum_primeFactors_rpow_mul_psi_le {P : ℕ} {g : ℕ → ℝ} {L w z D δ : ℝ}
    (hri : IsRosserIwaniecDensity P g L) (hw : 2 ≤ w) (hwz : w ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hD : 2 ≤ D) (hδ0 : 0 < δ)
    {psi : ℝ → ℝ} (hs1 : 1 < Real.log D / Real.log z)
    (hpsi_pos : ∀ {x : ℝ}, 0 < x → 0 < psi x) (hpsi_anti : AntitoneOn psi (Ioi 0)) :
    let s := Real.log D / Real.log z
    let u := Real.log D / Real.log w
    let η := L * u / Real.log D
    let V := ∏ q ∈ P.primeFactors, (1 - g q)
    ∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
        g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          (((Real.log D / Real.log (p : ℝ)) /
              (Real.log D / Real.log (p : ℝ) - 1)) ^ (1 / 6 : ℝ) *
            psi (Real.log D / Real.log (p : ℝ) - 1)) ≤
      V * (((1 + η) * (δ / s) + η) * ((s / (s - 1)) ^ (1 / 6 : ℝ) * psi (s - 1)) +
        ((1 + η) / s) * ∫ t in s..u, (t / (t - 1)) ^ (1 / 6 : ℝ) * psi (t - 1)) := by
  refine sum_primeFactors_mul_prod_lt_phi_le
    (phi := fun t ↦ (t / (t - 1)) ^ (1 / 6 : ℝ) * psi (t - 1))
    hri hw hwz hpz hD hδ0
    (fun t ht ↦ mul_nonneg
      (Real.rpow_nonneg (div_nonneg (by linarith only [ht.1, hs1])
        (by linarith only [ht.1, hs1])) _)
      (hpsi_pos (by linarith only [ht.1, hs1])).le)
    (fun a ha b hb hab ↦ mul_le_mul
      (rpow_div_sub_one_antitoneOn
        (Set.mem_Ioi.mpr (by linarith only [ha.1, hs1]))
        (Set.mem_Ioi.mpr (by linarith only [hb.1, hs1])) hab)
      (hpsi_anti
        (Set.mem_Ioi.mpr (by linarith only [ha.1, hs1]))
        (Set.mem_Ioi.mpr (by linarith only [hb.1, hs1])) (by linarith only [hab]))
      (hpsi_pos (by linarith only [hb.1, hs1])).le
      (Real.rpow_nonneg (div_nonneg (by linarith only [ha.1, hs1])
        (by linarith only [ha.1, hs1])) _))

/-! ### Uniform Rosser–Iwaniec Linear Sieve Induction -/

private lemma rosserIwaniec_true_ge3_step {L C : ℝ} (hL : 1 ≤ L)
    (hC_big : 2000 * (L + 2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) +
      Real.exp Real.eulerMascheroniConstant + 1) ≤ C)
    {n Q : ℕ} (hcard : Q.primeFactors.card ≤ n + 1) (hQ : Squarefree Q) {g : ℕ → ℝ} {z D : ℝ}
    (hri : IsRosserIwaniecDensity Q g L) (hz : 2 ≤ z) (hpz : ∀ p ∈ Q.primeFactors, (p : ℝ) < z)
    (hD : 2 ≤ D) (hD_36 : (10 ^ 36 : ℝ) ≤ Real.log D)
    (hD_L : (200 * L) ^ (3 / 2 : ℝ) ≤ Real.log D)
    (hD_M : ((1 + L / Real.log 2) / Real.log 2) ^ 6 ≤ Real.log D)
    (hs : 3 ≤ Real.log D / Real.log z)
    (ih_false : ∀ (Q' : ℕ), Q'.primeFactors.card ≤ n → Squarefree Q' → ∀ (z' D' : ℝ),
      IsRosserIwaniecDensity Q' g L → 2 ≤ z' → (∀ p ∈ Q'.primeFactors, (p : ℝ) < z') → 2 ≤ D' →
      2 ≤ Real.log D' / Real.log z' →
      (linearSievef (Real.log D' / Real.log z') - C * (Real.log D') ^ (-(1 / 6 : ℝ)) *
        linearSievePsiMinus (Real.log D' / Real.log z')) * ∏ q ∈ Q'.primeFactors, (1 - g q) ≤
      ∑ d ∈ Q'.divisors, linearSieveWeight false Q' D' d * g d) :
    ∑ d ∈ Q.divisors, linearSieveWeight true Q D d * g d ≤
      (linearSieveF (Real.log D / Real.log z) +
        (996 / 1000) * C * (Real.log D) ^ (-(1 / 6 : ℝ)) *
          linearSievePsiPlus (Real.log D / Real.log z)) *
        ∏ q ∈ Q.primeFactors, (1 - g q) := by
  -- Step 1: Set up large-D parameters and handle the large-u regime z ≤ w.
  rcases isRosserIwaniecDensity_iff.mp hri with ⟨_, hg, hgp, _⟩
  let y := Real.log D; let ε := y ^ (-(1 / 6 : ℝ)); let u₀ := ε⁻¹
  let w := Real.exp (y ^ (5 / 6 : ℝ)); let η := L * u₀ / y
  let s := y / Real.log z; let V := ∏ q ∈ Q.primeFactors, (1 - g q)
  let C₁ := 2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1)
  have hlogD : 0 < y := Real.log_pos (by linarith only [hD])
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith only [hz])
  have heps : 0 < ε := Real.rpow_pos_of_pos hlogD _
  have hV_pos : 0 < V := Finset.prod_pos fun q hq ↦ sub_pos.mpr (hgp q hq).2
  obtain ⟨hu₀_ge, heps_le, hw_ge2, hu₀_eq, hw_pow, hexp_mul, hu₀_cond, hη_le⟩ :=
    rosserIwaniec_large_D_params hL hD hD_36 hD_L hD_M
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith only [hw_ge2])
  have hpsi_s : linearSievePsiPlus s = Real.exp (-s) := linearSievePsiPlus_of_three_le hs
  have hC1_pos : 0 < C₁ := by positivity
  by_cases hzw : z ≤ w
  · have hsu₀ : u₀ ≤ s := by
      dsimp only [s, u₀, ε, y]; rw [← hu₀_eq]
      exact div_le_div_of_nonneg_left hlogD.le hlogz (Real.log_le_log (by linarith only [hz]) hzw)
    have hfl := (le_abs_self _).trans (abs_sum_divisors_linearSieveWeight_mul_sub_prod_le true
      hQ hri hz hpz (rpow_div_log_le_self hz hD)
      (cond_z_le_s hz hzw hsu₀ hu₀_cond (by linarith only [hL])))
    have hexp_s := exp_six_sub_three_halves_le (by linarith only [hu₀_ge]) hsu₀ hexp_mul
    have hF1 := (one_lt_linearSieveF (by linarith only [hs] : 0 < s)).le
    have hC996 : 1 ≤ (996 / 1000) * C := by
      linarith only [hC_big, hL, hC1_pos, Real.exp_pos Real.eulerMascheroniConstant]
    have h1 : ε * Real.exp (-s) ≤ (996 / 1000) * C * ε * Real.exp (-s) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left heps.le hC996) (Real.exp_pos _).le
    have hmain : 1 + Real.exp (6 - 3 / 2 * s) ≤
        linearSieveF s + (996 / 1000) * C * ε * linearSievePsiPlus s := by
      rw [hpsi_s]; linarith only [hF1, hexp_s, h1]
    have hmul := mul_le_mul_of_nonneg_right hmain hV_pos.le
    linarith only [hfl, hmul]
  -- Step 2: When w < z, combine the Q_w tail bound with Buchstab iteration and IH on Q_{< p}.
  push Not at hzw
  have hs_u₀ : s ≤ u₀ := by
    have hw_pos : 0 < w := by linarith only [hw_ge2]
    dsimp only [s, u₀, ε, y]; rw [← hu₀_eq]
    exact div_le_div_of_nonneg_left hlogD.le hlogw (Real.log_le_log hw_pos hzw.le)
  have hη_small : η ≤ 1 / 10000 := hη_le.trans (by linarith only [heps_le])
  have hqw := (le_abs_self _).trans (rosserIwaniec_qw_tail true (psi_s := linearSievePsiPlus s)
    hQ hri hw_ge2 hzw hpz hD hu₀_eq hw_pow hu₀_cond rfl hη_small (by linarith only [hs])
    heps hexp_mul (by rw [hpsi_s]; exact Real.exp_le_exp.mpr (by linarith only [hs_u₀])))
  have hbuch := sum_divisors_linearSieveWeight_buchstab (upper := true) (D := D) (w₁ := w) hQ hg
  have hterm : ∀ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
      let tp := y / Real.log (p : ℝ)
      g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
        (linearSievef (tp - 1) -
          C * ε * ((tp / (tp - 1)) ^ (1 / 6 : ℝ) * linearSievePsiMinus (tp - 1))) ≤
      (if true = false ∨ (p : ℝ) ^ 3 < D then
        g p * ∑ a ∈ (∏ q ∈ Q.primeFactors with q < p, q).divisors,
          linearSieveWeight (!true) (∏ q ∈ Q.primeFactors with q < p, q) (D / (p : ℝ)) a * g a
        else 0) := by
    intro p hp tp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hpw⟩
    obtain ⟨hp2, _, htp_ge, hp2D, hDp2, hQp_dvd, hQp_pf, hQp_card, hsp, hri_Qp, hpq⟩ :=
      qp_ind_setup hcard hQ hri hw_ge2 hpQ hpw hpz hD hz (by linarith only [hs])
    have hp3 : (p : ℝ) ^ 3 < D :=
      prime_pow_lt_of_le_div_log (by decide) hz hp2 (hpz p hpQ) hD (by exact_mod_cast hs)
    let Qp := ∏ q ∈ Q.primeFactors with q < p, q
    have hih := ih_false Qp hQp_card (hQ.squarefree_of_dvd hQp_dvd) (p : ℝ) (D / (p : ℝ))
      hri_Qp hp2 hpq hDp2 (by rw [hsp]; linarith only [hs, htp_ge])
    rw [hsp, rpow_log_div_prime_eq hD hp2 hp2D, hQp_pf] at hih
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hp3) h]
    exact (mul_le_mul_of_nonneg_left hih (hgp p hpQ).1).trans_eq' (by ring)
  -- Step 3: Apply Abel summation to PhiMinus and the damped PsiMinus remainder.
  let δ := ε / 1000; have hδ : 0 < δ := by positivity
  have hS1 := sum_primeFactors_mul_prod_lt_phi_le (phi := fun t ↦ linearSievePhiMinus (t - 1))
    hri hw_ge2 hzw.le hpz hD hδ (fun _ _ ↦ linearSievePhiMinus_nonneg _)
    (fun a _ b _ hab ↦ linearSievePhiMinus_antitone (by linarith only [hab]))
  have hS2 := sum_primeFactors_rpow_mul_psi_le hri hw_ge2 hzw.le hpz hD hδ
    (by linarith only [hs]) (fun {x} hx ↦ linearSievePsiMinus_pos hx) linearSievePsiMinus_antitoneOn
  rw [hu₀_eq] at hS1 hS2
  have hη_coeff : (1 + η) * (δ / s) + η ≤ (12 / 1000) * ε :=
    eta_coeff_le heps (by linarith only [hs]) hη_small hη_le
  have hS1_rhs : ((1 + η) * (δ / s) + η) * linearSievePhiMinus (s - 1) +
      ((1 + η) / s) * ∫ t in s..u₀, linearSievePhiMinus (t - 1) ≤
      linearSievePhiPlus s + (C₁ + C₁ / 100) * ε * linearSievePsiPlus s := by
    have hI : ((1 + η) / s) * ∫ t in s..u₀, linearSievePhiMinus (t - 1) ≤
        (1 + η) * linearSievePhiPlus s := by
      have hmul := mul_le_mul_of_nonneg_left
        (integral_linearSievePhiMinus_sub_one_le (by linarith only [hs]) hs_u₀)
        (show 0 ≤ (1 + η) / s by positivity)
      exact hmul.trans_eq (by dsimp only [s, y]; field_simp [hlogD.ne', hlogz.ne'])
    have hI2 : η * linearSievePhiPlus s ≤ (C₁ / 100) * ε * linearSievePsiPlus s := by
      rw [hpsi_s]; exact (mul_le_mul hη_le (linearSievePhiPlus_le_exp_neg (by linarith only [hs]))
        (linearSievePhiPlus_nonneg (by linarith only [hs])) (by positivity)).trans_eq (by ring)
    have hB : linearSievePhiMinus (s - 1) ≤ C₁ * Real.exp 1 * linearSievePsiPlus s := by
      rw [hpsi_s, show C₁ * Real.exp 1 * Real.exp (-s) = C₁ * Real.exp (-(s - 1)) by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
      exact linearSievePhiMinus_le_exp_neg (by linarith only [hs])
    have hB2 := mul_le_mul hη_coeff hB (linearSievePhiMinus_nonneg _) (by positivity)
    have hnn : 0 ≤ C₁ * ε * linearSievePsiPlus s :=
      mul_nonneg (by positivity) (linearSievePsiPlus_pos (by linarith only [hs])).le
    have he1 : (12 / 1000) * Real.exp 1 ≤ 1 := by linarith only [Real.exp_one_lt_d9]
    have hB3 : ((12 / 1000) * ε) * (C₁ * Real.exp 1 * linearSievePsiPlus s) ≤
        C₁ * ε * linearSievePsiPlus s := by
      rw [show ((12 / 1000) * ε) * (C₁ * Real.exp 1 * linearSievePsiPlus s) =
        ((12 / 1000) * Real.exp 1) * (C₁ * ε * linearSievePsiPlus s) by ring]
      exact (mul_le_mul_of_nonneg_right he1 hnn).trans_eq (one_mul _)
    linarith only [hI, hI2, hB2, hB3]
  have hS2_rhs : ((1 + η) * (δ / s) + η) *
        ((s / (s - 1)) ^ (1 / 6 : ℝ) * linearSievePsiMinus (s - 1)) +
      ((1 + η) / s) * ∫ t in s..u₀, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiMinus (t - 1) ≤
      (993 / 1000) * linearSievePsiPlus s := by
    have hI : ((1 + η) / s) *
          ∫ t in s..u₀, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiMinus (t - 1) ≤
        (1 + η) * ((99 / 100) * linearSievePsiPlus s) := by
      have hmul := mul_le_mul_of_nonneg_left
        (integral_rpow_mul_linearSievePsiMinus_sub_one_le hs hs_u₀)
        (show 0 ≤ (1 + η) / s by positivity)
      exact hmul.trans_eq (by dsimp only [s, y]; field_simp [hlogD.ne', hlogz.ne'])
    have hr : (s / (s - 1)) ^ (1 / 6 : ℝ) ≤ 107 / 100 :=
      (rpow_div_sub_one_antitoneOn (by norm_num : (1 : ℝ) < 3)
        (by change 1 < s; linarith only [hs]) hs).trans
        (rpow_one_sixth_le_of_le (by norm_num) (by norm_num) (by norm_num))
    have hm : linearSievePsiMinus (s - 1) ≤ 6 * linearSievePsiPlus s := by
      rw [hpsi_s]
      have h1 := linearSievePsiMinus_le_two_mul_exp_neg (by linarith only [hs] : 1 ≤ s - 1)
      rw [show Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) by
        rw [← Real.exp_add]; congr 1; ring] at h1
      have he2 : 2 * Real.exp 1 ≤ 6 := by linarith only [Real.exp_one_lt_d9]
      have h2 : 2 * (Real.exp 1 * Real.exp (-s)) ≤ 6 * Real.exp (-s) :=
        (mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le).trans_eq' (by ring)
      linarith only [h1, h2]
    have hB := mul_le_mul (hη_coeff.trans (by linarith only [heps_le] : (12 / 1000) * ε ≤
      2 / 10000))
      (mul_le_mul hr hm (linearSievePsiMinus_pos (by linarith only [hs])).le (by norm_num))
      (mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith only [hs])
        (by linarith only [hs])) _) (linearSievePsiMinus_pos (by linarith only [hs])).le)
          (by norm_num)
    have hps_nn := (linearSievePsiPlus_pos (by linarith only [hs] : 0 < s)).le
    have h1 : (1 + η) * ((99 / 100) * linearSievePsiPlus s) ≤
        (1 + 1 / 10000) * (99 / 100) * linearSievePsiPlus s := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [hη_small]) (by positivity)
    have hnum : (2 / 10000 : ℝ) * (107 / 100 * 6) + (1 + 1 / 10000) * (99 / 100) ≤ 993 / 1000 := by
      norm_num
    have hnum' := mul_le_mul_of_nonneg_right hnum hps_nn
    linarith only [hI, hB, h1, hnum']
  -- Step 4: Assemble the contraction bound with damping factor 996/1000.
  have hsum_le := Finset.sum_le_sum hterm
  have hC_pos : 0 < C := by
    linarith only [hC_big, hL, hC1_pos, Real.exp_pos Real.eulerMascheroniConstant]
  have hcomb : ∑ d ∈ Q.divisors, linearSieveWeight true Q D d * g d ≤
      V + ε * linearSievePsiPlus s * V +
      V * (linearSievePhiPlus s + (C₁ + C₁ / 100) * ε * linearSievePsiPlus s) +
      C * ε * (V * ((993 / 1000) * linearSievePsiPlus s)) := by
    have hS1' := hS1.trans (mul_le_mul_of_nonneg_left hS1_rhs hV_pos.le)
    have hS2' := mul_le_mul_of_nonneg_left (hS2.trans (mul_le_mul_of_nonneg_left hS2_rhs hV_pos.le))
      (show 0 ≤ C * ε by positivity)
    have halg : V + (∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * ∏ q ∈ Q.primeFactors with q < p, (1 - g q)) -
        ∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
            (linearSievef (y / Real.log (p : ℝ) - 1) - C * ε * (((y / Real.log (p : ℝ)) /
              (y / Real.log (p : ℝ) - 1)) ^ (1 / 6 : ℝ) *
                linearSievePsiMinus (y / Real.log (p : ℝ) - 1))) =
        V + (∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
            linearSievePhiMinus (y / Real.log (p : ℝ) - 1)) +
        C * ε * ∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
            (((y / Real.log (p : ℝ)) / (y / Real.log (p : ℝ) - 1)) ^ (1 / 6 : ℝ) *
              linearSievePsiMinus (y / Real.log (p : ℝ) - 1)) := by
      rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib, add_sub_assoc,
        ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [linearSievePhiMinus_apply]; ring
    linarith only [hbuch, hqw, hsum_le, hS1', hS2', halg]
  have hslack : (1 + C₁ + C₁ / 100) + (993 / 1000) * C ≤ (996 / 1000) * C := by
    have hE : 0 < Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) := Real.exp_pos _
    have hC_big' : 2000 * (L + C₁ + Real.exp Real.eulerMascheroniConstant + 1) ≤ C := hC_big
    linarith only [hC_big', hL, hC1_pos, Real.exp_pos Real.eulerMascheroniConstant]
  have hnn : 0 ≤ ε * linearSievePsiPlus s * V :=
    mul_nonneg (mul_nonneg heps.le (linearSievePsiPlus_pos (by linarith only [hs])).le) hV_pos.le
  have hF : 1 + linearSievePhiPlus s = linearSieveF s := by rw [linearSievePhiPlus_apply]; ring
  have hmul := mul_le_mul_of_nonneg_right hslack hnn
  have h_id1 : V + ε * linearSievePsiPlus s * V +
      V * (linearSievePhiPlus s + (C₁ + C₁ / 100) * ε * linearSievePsiPlus s) +
      C * ε * (V * ((993 / 1000) * linearSievePsiPlus s)) =
      (1 + linearSievePhiPlus s) * V +
        ((1 + C₁ + C₁ / 100) + (993 / 1000) * C) * (ε * linearSievePsiPlus s * V) := by ring
  have h_id2 : (linearSieveF s + (996 / 1000) * C * ε * linearSievePsiPlus s) * V =
      linearSieveF s * V + ((996 / 1000) * C) * (ε * linearSievePsiPlus s * V) := by ring
  change ∑ d ∈ Q.divisors, linearSieveWeight true Q D d * g d ≤
    (linearSieveF s + (996 / 1000) * C * ε * linearSievePsiPlus s) * V
  rw [h_id2, ← hF]
  linarith only [hcomb, hmul, h_id1]

private lemma rosserIwaniec_true_lt3_step {L C : ℝ} (hL : 1 ≤ L)
    (hC_big : 2000 * (L + 2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) +
      Real.exp Real.eulerMascheroniConstant + 1) ≤ C)
    {Q : ℕ} (hQ : Squarefree Q) {g : ℕ → ℝ} {z D : ℝ} (hri : IsRosserIwaniecDensity Q g L)
    (hz : 2 ≤ z) (hpz : ∀ p ∈ Q.primeFactors, (p : ℝ) < z) (hD : 2 ≤ D)
    (hD_36 : (10 ^ 36 : ℝ) ≤ Real.log D) (hD_L : (200 * L) ^ (3 / 2 : ℝ) ≤ Real.log D)
    (hD_M : ((1 + L / Real.log 2) / Real.log 2) ^ 6 ≤ Real.log D)
    (hs1 : 1 ≤ Real.log D / Real.log z) (hs3 : Real.log D / Real.log z < 3)
    (hge3 : ∀ {Q₁ : ℕ} {z₁ : ℝ}, Q₁ ∣ Q → 2 ≤ z₁ → (∀ p ∈ Q₁.primeFactors, (p : ℝ) < z₁) →
      3 ≤ Real.log D / Real.log z₁ →
      ∑ d ∈ Q₁.divisors, linearSieveWeight true Q₁ D d * g d ≤
        (linearSieveF (Real.log D / Real.log z₁) +
          (996 / 1000) * C * (Real.log D) ^ (-(1 / 6 : ℝ)) *
            linearSievePsiPlus (Real.log D / Real.log z₁)) *
          ∏ q ∈ Q₁.primeFactors, (1 - g q)) :
    ∑ d ∈ Q.divisors, linearSieveWeight true Q D d * g d ≤
      (linearSieveF (Real.log D / Real.log z) +
        C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiPlus (Real.log D / Real.log z)) *
        ∏ q ∈ Q.primeFactors, (1 - g q) := by
  -- Step 1: Truncate Q to primes below z₁ = D^{1/3} so s₁ = 3, where the s ≥ 3 bound applies.
  let y := Real.log D; let ε := y ^ (-(1 / 6 : ℝ)); let u₀ := ε⁻¹
  let s := y / Real.log z; let V := ∏ q ∈ Q.primeFactors, (1 - g q)
  have hlogD : 0 < y := Real.log_pos (by linarith only [hD])
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith only [hz])
  have heps : 0 < ε := Real.rpow_pos_of_pos hlogD _
  have hV_pos : 0 < V := Finset.prod_pos fun q hq ↦
    sub_pos.mpr ((isRosserIwaniecDensity_iff.mp hri).2.2.1 q hq).2
  obtain ⟨hu₀_ge, heps_le, _, _, _, _, _, hη_le⟩ :=
    rosserIwaniec_large_D_params hL hD hD_36 hD_L hD_M
  let z₁ : ℝ := D ^ (1 / 3 : ℝ)
  have hlogz₁ : Real.log z₁ = y / 3 := by
    dsimp only [z₁, y]; rw [Real.log_rpow (by linarith only [hD])]; ring
  have hz₁_ge2 : 2 ≤ z₁ :=
    (Real.log_le_log_iff zero_lt_two (Real.rpow_pos_of_pos (by linarith only [hD]) _)).mp
      (by rw [hlogz₁]; linarith only [hD_36, Real.log_two_lt_d9])
  have hz₁_le : z₁ ≤ z :=
    (Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith only [hD]) _)
      (by linarith only [hz])).mp
      (by rw [hlogz₁]; have := (div_lt_iff₀ hlogz).mp hs3; dsimp only [y]; linarith only [this])
  let Q₁ := ∏ q ∈ Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ^ 3 < D), q
  have hQ₁_dvd : Q₁ ∣ Q := (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_of_squarefree hQ).dvd
  have hQ₁_flt : Q₁.primeFactors = Q.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) < z₁) := by
    rw [Nat.primeFactors_prod fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
    ext q; simp only [Finset.mem_filter, z₁]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    · have h1 := Real.rpow_lt_rpow (Nat.cast_nonneg q) h (by norm_num : (0 : ℝ) < 3)
      rw [← Real.rpow_mul (by linarith only [hD]), show (1 / 3 : ℝ) * 3 = 1 by norm_num,
        Real.rpow_one, show (q : ℝ) ^ (3 : ℝ) = (q : ℝ) ^ 3 by
          exact_mod_cast Real.rpow_natCast (q : ℝ) 3] at h1
      exact h1
  have hs₁_eq : Real.log D / Real.log z₁ = 3 := by
    rw [hlogz₁]; dsimp only [y]; field_simp [hlogD.ne']
  have hA := hge3 hQ₁_dvd hz₁_ge2
    (fun p hp ↦ by rw [hQ₁_flt] at hp; exact (Finset.mem_filter.mp hp).2) hs₁_eq.ge
  rw [hs₁_eq, ← sum_divisors_linearSieveWeight_true_filter_cube_lt hQ] at hA
  -- Step 2: Relate V(Q₁) to V(Q) * (3 / s) * (1 + 3L / y) and absorb into 0.004 C.
  have hVQ₁ : ∏ q ∈ Q₁.primeFactors, (1 - g q) ≤ V * (3 / s) * (1 + 3 * L / y) := by
    rw [hQ₁_flt]; refine (prod_primeFactors_filter_lt_le_of_isRosserIwaniecDensity
      hri hz₁_ge2 hz₁_le hpz).trans_eq ?_
    rw [hlogz₁]; change _ = (∏ q ∈ Q.primeFactors, (1 - g q)) * (3 / (Real.log D / Real.log z)) *
      (1 + 3 * L / Real.log D)
    dsimp only [y]; field_simp [hlogD.ne', hlogz.ne']
  have hF3 : linearSieveF 3 * (3 / s) = linearSieveF s := by
    rw [linearSieveF_of_pos_le_three (by norm_num) le_rfl,
      linearSieveF_of_pos_le_three (by linarith only [hs1]) hs3.le]
    dsimp only [s, y]; field_simp [hlogD.ne', hlogz.ne']
  have hp3 : linearSievePsiPlus 3 * (3 / s) = linearSievePsiPlus s := by
    rw [linearSievePsiPlus_of_three_le le_rfl, linearSievePsiPlus_of_le_three hs3.le]; ring
  have h3Ly : 3 * L / y ≤ 3 * ε / 10 ^ 8 := by
    rw [show 3 * L / y =
      (3 / u₀) * (L * u₀ / y) by field_simp [show u₀ ≠ 0 by linarith only [hu₀_ge]]]
    exact (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hu₀_ge)
      hη_le (by positivity) (by positivity)).trans_eq (by ring)
  have h3Ly_F : (3 * L / y) * linearSieveF s ≤ (1 / 1000) * C * ε * linearSievePsiPlus s := by
    have hFeq : linearSieveF s = (2 / 3) * Real.exp Real.eulerMascheroniConstant *
        Real.exp 3 * linearSievePsiPlus s := by
      rw [linearSieveF_of_pos_le_three (by linarith only [hs1]) hs3.le,
        linearSievePsiPlus_of_le_three hs3.le]
      rw [show (2 / 3) * Real.exp Real.eulerMascheroniConstant * Real.exp 3 *
        (3 / s * Real.exp (-3)) = 2 * Real.exp Real.eulerMascheroniConstant / s *
        (Real.exp 3 * Real.exp (-3)) by ring, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]
    have he3 : Real.exp 3 ≤ 21 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 := Real.exp_one_lt_d9; have h0 := (Real.exp_pos 1).le
      have h2 : Real.exp 1 ^ 2 ≤ (2.72 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hps_nn := (linearSievePsiPlus_pos (by linarith only [hs1] : 0 < s)).le
    have h1 : (42 / 10 ^ 8) * Real.exp Real.eulerMascheroniConstant ≤ (1 / 1000) * C := by
      linarith only [hC_big, hL, Real.exp_pos Real.eulerMascheroniConstant,
        Real.exp_pos (Real.eulerMascheroniConstant + 2 + Real.exp 1)]
    rw [hFeq]
    calc _ ≤ (3 * ε / 10 ^ 8) *
          ((2 / 3) * Real.exp Real.eulerMascheroniConstant * 21 * linearSievePsiPlus s) :=
        mul_le_mul h3Ly
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he3 (by positivity)) hps_nn)
          (by positivity) (by positivity)
      _ = ((42 / 10 ^ 8) * Real.exp Real.eulerMascheroniConstant) *
            (ε * linearSievePsiPlus s) := by ring
      _ ≤ ((1 / 1000) * C) * (ε * linearSievePsiPlus s) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hC0 : 0 ≤ C := le_trans (by positivity) hC_big
  have hstep := hA.trans (mul_le_mul_of_nonneg_left hVQ₁ (by
    have hF3_nn : 0 ≤ linearSieveF 3 := by
      linarith only [one_lt_linearSieveF (by norm_num : (0 : ℝ) < 3)]
    have hp3_nn : 0 ≤ linearSievePsiPlus 3 :=
      (linearSievePsiPlus_pos (by norm_num : (0 : ℝ) < 3)).le
    have hrp_nn : 0 ≤ (Real.log D) ^ (-(1 / 6 : ℝ)) := heps.le
    positivity))
  have hfac : (linearSieveF 3 + (996 / 1000) * C * ε * linearSievePsiPlus 3) *
        (V * (3 / s) * (1 + 3 * L / y)) =
      ((linearSieveF s + (996 / 1000) * C * ε * linearSievePsiPlus s) * (1 + 3 * L / y)) * V := by
    rw [show (linearSieveF 3 + (996 / 1000) * C * ε * linearSievePsiPlus 3) *
        (V * (3 / s) * (1 + 3 * L / y)) =
      ((linearSieveF 3 * (3 / s) +
          (996 / 1000) * C * ε * (linearSievePsiPlus 3 * (3 / s))) *
        (1 + 3 * L / y)) * V by ring, hF3, hp3]
  have hcomb : (linearSieveF s + (996 / 1000) * C * ε * linearSievePsiPlus s) * (1 + 3 * L / y) ≤
      linearSieveF s + C * ε * linearSievePsiPlus s := by
    have hnn : 0 ≤ C * ε * linearSievePsiPlus s :=
      mul_nonneg (by positivity) (linearSievePsiPlus_pos (by linarith only [hs1])).le
    have htiny : 3 * L / y ≤ 1 / 1000 := h3Ly.trans (by linarith only [heps_le])
    have h1 : (996 / 1000) * C * ε * linearSievePsiPlus s * (3 * L / y) ≤
        (1 / 1000) * C * ε * linearSievePsiPlus s := by
      calc (996 / 1000) * C * ε * linearSievePsiPlus s * (3 * L / y)
          = (996 / 1000) * (C * ε * linearSievePsiPlus s * (3 * L / y)) := by ring
        _ ≤ (996 / 1000) * (C * ε * linearSievePsiPlus s * (1 / 1000)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htiny hnn) (by norm_num)
        _ ≤ 1 * (C * ε * linearSievePsiPlus s * (1 / 1000)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 1000) * C * ε * linearSievePsiPlus s := by ring
    have h2 : (996 / 1000 : ℝ) * C * ε * linearSievePsiPlus s +
        (1 / 1000) * C * ε * linearSievePsiPlus s ≤
        997 / 1000 * (C * ε * linearSievePsiPlus s) := by
      linarith only [hnn]
    calc (linearSieveF s + (996 / 1000) * C * ε * linearSievePsiPlus s) * (1 + 3 * L / y)
        = linearSieveF s + (3 * L / y) * linearSieveF s +
            (996 / 1000) * C * ε * linearSievePsiPlus s +
            (996 / 1000) * C * ε * linearSievePsiPlus s * (3 * L / y) := by ring
      _ ≤ linearSieveF s + (1 / 1000) * C * ε * linearSievePsiPlus s +
            ((996 / 1000) * C * ε * linearSievePsiPlus s +
              (1 / 1000) * C * ε * linearSievePsiPlus s) := by
          linarith only [h3Ly_F, h1]
      _ ≤ linearSieveF s + (1 / 1000) * C * ε * linearSievePsiPlus s +
            997 / 1000 * (C * ε * linearSievePsiPlus s) := by
          linarith only [h2]
      _ = linearSieveF s + (998 / 1000 : ℝ) * (C * ε * linearSievePsiPlus s) := by ring
      _ ≤ linearSieveF s + 1 * (C * ε * linearSievePsiPlus s) :=
          add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) hnn) _
      _ = linearSieveF s + C * ε * linearSievePsiPlus s := by ring
  rw [hfac] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right hcomb hV_pos.le)

private lemma rosserIwaniec_false_step {L C : ℝ} (hL : 1 ≤ L)
    (hC_big : 2000 * (L + 2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) +
      Real.exp Real.eulerMascheroniConstant + 1) ≤ C)
    {n Q : ℕ} (hcard : Q.primeFactors.card ≤ n + 1) (hQ : Squarefree Q) {g : ℕ → ℝ} {z D : ℝ}
    (hri : IsRosserIwaniecDensity Q g L) (hz : 2 ≤ z) (hpz : ∀ p ∈ Q.primeFactors, (p : ℝ) < z)
    (hD : 2 ≤ D) (hD_36 : (10 ^ 36 : ℝ) ≤ Real.log D)
    (hD_L : (200 * L) ^ (3 / 2 : ℝ) ≤ Real.log D)
    (hD_M : ((1 + L / Real.log 2) / Real.log 2) ^ 6 ≤ Real.log D)
    (hs2 : 2 ≤ Real.log D / Real.log z)
    (ih_true : ∀ (Q' : ℕ), Q'.primeFactors.card ≤ n → Squarefree Q' → ∀ (z' D' : ℝ),
      IsRosserIwaniecDensity Q' g L → 2 ≤ z' → (∀ p ∈ Q'.primeFactors, (p : ℝ) < z') → 2 ≤ D' →
      1 ≤ Real.log D' / Real.log z' →
      ∑ d ∈ Q'.divisors, linearSieveWeight true Q' D' d * g d ≤
        (linearSieveF (Real.log D' / Real.log z') + C * (Real.log D') ^ (-(1 / 6 : ℝ)) *
          linearSievePsiPlus (Real.log D' / Real.log z')) * ∏ q ∈ Q'.primeFactors, (1 - g q)) :
    (linearSievef (Real.log D / Real.log z) -
      C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiMinus (Real.log D / Real.log z)) *
        ∏ q ∈ Q.primeFactors, (1 - g q) ≤
      ∑ d ∈ Q.divisors, linearSieveWeight false Q D d * g d := by
  -- Step 1: Set up large-D parameters and handle the large-u regime z ≤ w.
  rcases isRosserIwaniecDensity_iff.mp hri with ⟨_, hg, hgp, _⟩
  let y := Real.log D; let ε := y ^ (-(1 / 6 : ℝ)); let u₀ := ε⁻¹
  let w := Real.exp (y ^ (5 / 6 : ℝ)); let η := L * u₀ / y
  let s := y / Real.log z; let V := ∏ q ∈ Q.primeFactors, (1 - g q)
  let C₁ := 2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1)
  have hlogD : 0 < y := Real.log_pos (by linarith only [hD])
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith only [hz])
  have heps : 0 < ε := Real.rpow_pos_of_pos hlogD _
  have hV_pos : 0 < V := Finset.prod_pos fun q hq ↦ sub_pos.mpr (hgp q hq).2
  obtain ⟨hu₀_ge, heps_le, hw_ge2, hu₀_eq, hw_pow, hexp_mul, hu₀_cond, hη_le⟩ :=
    rosserIwaniec_large_D_params hL hD hD_36 hD_L hD_M
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith only [hw_ge2])
  have hC1_pos : 0 < C₁ := by positivity
  by_cases hzw : z ≤ w
  · have hsu₀ : u₀ ≤ s := by
      dsimp only [s, u₀, ε, y]; rw [← hu₀_eq]
      exact div_le_div_of_nonneg_left hlogD.le hlogz (Real.log_le_log (by linarith only [hz]) hzw)
    have hfl := (abs_le.mp (abs_sum_divisors_linearSieveWeight_mul_sub_prod_le false
      hQ hri hz hpz (rpow_div_log_le_self hz hD)
      (cond_z_le_s hz hzw hsu₀ hu₀_cond (by linarith only [hL])))).1
    have hexp_s := exp_six_sub_three_halves_le (by linarith only [hu₀_ge]) hsu₀ hexp_mul
    have hpm : linearSievePsiMinus s = Real.exp (-s) :=
      linearSievePsiMinus_of_three_le (by linarith only [hu₀_ge, hsu₀])
    have hf1 := (linearSievef_lt_one s).le
    have hC1 : 1 ≤ C := by
      linarith only [hC_big, hL, hC1_pos, Real.exp_pos Real.eulerMascheroniConstant]
    have h1 : ε * Real.exp (-s) ≤ C * ε * Real.exp (-s) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left heps.le hC1) (Real.exp_pos _).le
    have hmain : linearSievef s - C * ε * linearSievePsiMinus s ≤ 1 - Real.exp (6 - 3 / 2 * s) := by
      rw [hpm]; linarith only [hf1, hexp_s, h1]
    have hmul := mul_le_mul_of_nonneg_right hmain hV_pos.le
    linarith only [hfl, hmul]
  -- Step 2: When w < z, combine the Q_w tail bound with Buchstab iteration and IH on Q_{< p}.
  push Not at hzw
  have hs_u₀ : s ≤ u₀ := by
    have hw_pos : 0 < w := by linarith only [hw_ge2]
    dsimp only [s, u₀, ε, y]; rw [← hu₀_eq]
    exact div_le_div_of_nonneg_left hlogD.le hlogw (Real.log_le_log hw_pos hzw.le)
  have hη_small : η ≤ 1 / 10000 := hη_le.trans (by linarith only [heps_le])
  have hpm_ge : Real.exp (-u₀) ≤ linearSievePsiMinus s := by
    refine le_trans ?_ (linearSievePsiPlus_le_linearSievePsiMinus (by linarith only [hs2]))
    rw [linearSievePsiPlus_apply]; split_ifs with hs3
    · have hle3 : -u₀ ≤ -3 := by linarith only [hu₀_ge]
      exact (Real.exp_le_exp.mpr hle3).trans
        (le_mul_of_one_le_left (Real.exp_pos (-3)).le
          ((one_le_div (by linarith only [hs2])).mpr hs3))
    · exact Real.exp_le_exp.mpr (by linarith only [hs_u₀])
  have hqw := (abs_le.mp (rosserIwaniec_qw_tail false hQ hri hw_ge2 hzw hpz hD hu₀_eq
    hw_pow hu₀_cond rfl hη_small hs2 heps hexp_mul hpm_ge)).1
  have hbuch := sum_divisors_linearSieveWeight_buchstab (upper := false) (D := D) (w₁ := w) hQ hg
  have hterm : ∀ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
      let tp := y / Real.log (p : ℝ)
      (if false = false ∨ (p : ℝ) ^ 3 < D then
        g p * ∑ a ∈ (∏ q ∈ Q.primeFactors with q < p, q).divisors,
          linearSieveWeight (!false) (∏ q ∈ Q.primeFactors with q < p, q) (D / (p : ℝ)) a * g a
        else 0) ≤
      g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
        (linearSieveF (tp - 1) +
          C * ε * ((tp / (tp - 1)) ^ (1 / 6 : ℝ) * linearSievePsiPlus (tp - 1))) := by
    intro p hp tp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hpw⟩
    obtain ⟨hp2, _, htp_ge, hp2D, hDp2, hQp_dvd, hQp_pf, hQp_card, hsp, hri_Qp, hpq⟩ :=
      qp_ind_setup hcard hQ hri hw_ge2 hpQ hpw hpz hD hz hs2
    let Qp := ∏ q ∈ Q.primeFactors with q < p, q
    have hih := ih_true Qp hQp_card (hQ.squarefree_of_dvd hQp_dvd) (p : ℝ) (D / (p : ℝ))
      hri_Qp hp2 hpq hDp2 (by rw [hsp]; linarith only [hs2, htp_ge])
    rw [hsp, rpow_log_div_prime_eq hD hp2 hp2D, hQp_pf] at hih
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
    exact (mul_le_mul_of_nonneg_left hih (hgp p hpQ).1).trans_eq (by ring)
  -- Step 3: Apply Abel summation to PhiPlus and the damped PsiPlus remainder.
  let δ := ε / 1000; have hδ : 0 < δ := by positivity
  have hS1 := sum_primeFactors_mul_prod_lt_phi_le (phi := fun t ↦ linearSievePhiPlus (t - 1))
    hri hw_ge2 hzw.le hpz hD hδ
    (fun t ht ↦ linearSievePhiPlus_nonneg (by linarith only [ht.1, hs2]))
    (fun a ha b hb hab ↦ linearSievePhiPlus_antitoneOn
      (Set.mem_Ioi.mpr (by linarith only [ha.1, hs2]))
      (Set.mem_Ioi.mpr (by linarith only [hb.1, hs2])) (by linarith only [hab]))
  have hS2 := sum_primeFactors_rpow_mul_psi_le hri hw_ge2 hzw.le hpz hD hδ
    (by linarith only [hs2]) (fun {x} hx ↦ linearSievePsiPlus_pos hx) linearSievePsiPlus_antitoneOn
  rw [hu₀_eq] at hS1 hS2
  have hexp_pm : Real.exp (-s) ≤ 3 * linearSievePsiMinus s := by
    refine le_trans ?_
      (mul_le_mul_of_nonneg_left (linearSievePsiPlus_le_linearSievePsiMinus
        (by linarith only [hs2])) (by norm_num))
    rw [linearSievePsiPlus_apply]; split_ifs with hs3
    · have h1 : Real.exp (-s) ≤ Real.exp 1 * Real.exp (-3) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hs2])
      have h2 : (1 : ℝ) ≤ 3 / s := (one_le_div (by linarith only [hs2])).mpr hs3
      have h3 : Real.exp 1 * Real.exp (-3) ≤ 3 * Real.exp (-3) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos _).le
      exact h1.trans (h3.trans ((le_mul_of_one_le_left (by positivity) h2).trans_eq (by ring)))
    · exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
  have hη_coeff : (1 + η) * (δ / s) + η ≤ (12 / 1000) * ε :=
    eta_coeff_le heps hs2 hη_small hη_le
  have hS1_rhs : ((1 + η) * (δ / s) + η) * linearSievePhiPlus (s - 1) +
      ((1 + η) / s) * ∫ t in s..u₀, linearSievePhiPlus (t - 1) ≤
      linearSievePhiMinus s + (C₁ + 3 * C₁ / 100) * ε * linearSievePsiMinus s := by
    have hI : ((1 + η) / s) * ∫ t in s..u₀, linearSievePhiPlus (t - 1) ≤
        (1 + η) * linearSievePhiMinus s := by
      have hmul := mul_le_mul_of_nonneg_left
        (integral_linearSievePhiPlus_sub_one_le hs2 hs_u₀)
        (show 0 ≤ (1 + η) / s by positivity)
      exact hmul.trans_eq (by dsimp only [s, y]; field_simp [hlogD.ne', hlogz.ne'])
    have hI2 : η * linearSievePhiMinus s ≤ (3 * C₁ / 100) * ε * linearSievePsiMinus s :=
      (mul_le_mul hη_le ((linearSievePhiMinus_le_exp_neg (by linarith only [hs2])).trans
        (mul_le_mul_of_nonneg_left hexp_pm (by positivity)))
        (linearSievePhiMinus_nonneg _) (by positivity)).trans_eq (by ring)
    have hB : linearSievePhiPlus (s - 1) ≤ 9 * C₁ * linearSievePsiMinus s := by
      have hp1 := linearSievePhiPlus_le_exp_neg (by linarith only [hs2] : 1 ≤ s - 1)
      rw [show Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) by
        rw [← Real.exp_add]; congr 1; ring] at hp1
      have h3 : Real.exp 1 * Real.exp (-s) ≤ 9 * linearSievePsiMinus s :=
        (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
          (Real.exp_pos _).le).trans
          ((mul_le_mul_of_nonneg_left hexp_pm (by norm_num)).trans_eq (by ring))
      exact hp1.trans ((mul_le_mul_of_nonneg_left h3 hC1_pos.le).trans_eq (by ring))
    have hB2 := mul_le_mul hη_coeff hB (linearSievePhiPlus_nonneg (by linarith only [hs2]))
      (by positivity)
    have hnn : 0 ≤ C₁ * ε * linearSievePsiMinus s :=
      mul_nonneg (by positivity) (linearSievePsiMinus_pos (by linarith only [hs2])).le
    have hB3 : ((12 / 1000) * ε) * (9 * C₁ * linearSievePsiMinus s) ≤
        C₁ * ε * linearSievePsiMinus s := by
      rw [show ((12 / 1000) * ε) * (9 * C₁ * linearSievePsiMinus s) =
        (108 / 1000) * (C₁ * ε * linearSievePsiMinus s) by ring]
      exact (mul_le_mul_of_nonneg_right (by norm_num : (108 / 1000 : ℝ) ≤ 1) hnn).trans_eq
        (one_mul _)
    linarith only [hI, hI2, hB2, hB3]
  have hS2_rhs : ((1 + η) * (δ / s) + η) *
        ((s / (s - 1)) ^ (1 / 6 : ℝ) * linearSievePsiPlus (s - 1)) +
      ((1 + η) / s) * ∫ t in s..u₀, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiPlus (t - 1) ≤
      (994 / 1000) * linearSievePsiMinus s := by
    have hI : ((1 + η) / s) *
          ∫ t in s..u₀, (t / (t - 1)) ^ (1 / 6 : ℝ) * linearSievePsiPlus (t - 1) ≤
        (1 + η) * ((99 / 100) * linearSievePsiMinus s) := by
      have hmul := mul_le_mul_of_nonneg_left
        (integral_rpow_mul_linearSievePsiPlus_sub_one_le hs2 hs_u₀)
        (show 0 ≤ (1 + η) / s by positivity)
      exact hmul.trans_eq (by dsimp only [s, y]; field_simp [hlogD.ne', hlogz.ne'])
    have hr : (s / (s - 1)) ^ (1 / 6 : ℝ) ≤ 9 / 8 :=
      (rpow_div_sub_one_antitoneOn (by norm_num : (1 : ℝ) < 2)
        (by change 1 < s; linarith only [hs2]) hs2).trans
        (rpow_one_sixth_le_of_le (by norm_num) (by norm_num) (by norm_num))
    have hp1 : linearSievePsiPlus (s - 1) ≤ 9 * linearSievePsiMinus s := by
      have h1 := linearSievePsiPlus_le_exp_neg (by linarith only [hs2] : 1 ≤ s - 1)
      rw [show Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) by
        rw [← Real.exp_add]; congr 1; ring] at h1
      have h3 : Real.exp 1 * Real.exp (-s) ≤ 9 * linearSievePsiMinus s :=
        (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
          (Real.exp_pos _).le).trans
          ((mul_le_mul_of_nonneg_left hexp_pm (by norm_num)).trans_eq (by ring))
      exact h1.trans h3
    have hB := mul_le_mul
      (hη_coeff.trans (by linarith only [heps_le] : (12 / 1000) * ε ≤ 2 / 10000))
      (mul_le_mul hr hp1 (linearSievePsiPlus_pos (by linarith only [hs2])).le (by norm_num))
      (mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith only [hs2])
        (by linarith only [hs2])) _) (linearSievePsiPlus_pos (by linarith only [hs2])).le)
      (by norm_num)
    have hpm_nn := (linearSievePsiMinus_pos (by linarith only [hs2] : 0 < s)).le
    have h1 : (1 + η) * ((99 / 100) * linearSievePsiMinus s) ≤
        (1 + 1 / 10000) * (99 / 100) * linearSievePsiMinus s := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [hη_small]) (by positivity)
    have hnum : (2 / 10000 : ℝ) * (9 / 8 * 9) + (1 + 1 / 10000) * (99 / 100) ≤ 994 / 1000 := by
      norm_num
    have hnum' := mul_le_mul_of_nonneg_right hnum hpm_nn
    linarith only [hI, hB, h1, hnum']
  -- Step 4: Assemble the lower contraction bound.
  have hsum_le := Finset.sum_le_sum hterm
  have hC_pos : 0 < C := by
    linarith only [hC_big, hL, hC1_pos, Real.exp_pos Real.eulerMascheroniConstant]
  have hcomb : V - ε * linearSievePsiMinus s * V -
      V * (linearSievePhiMinus s + (C₁ + 3 * C₁ / 100) * ε * linearSievePsiMinus s) -
      C * ε * (V * ((994 / 1000) * linearSievePsiMinus s)) ≤
      ∑ d ∈ Q.divisors, linearSieveWeight false Q D d * g d := by
    have hS1' := hS1.trans (mul_le_mul_of_nonneg_left hS1_rhs hV_pos.le)
    have hS2' := mul_le_mul_of_nonneg_left (hS2.trans (mul_le_mul_of_nonneg_left hS2_rhs hV_pos.le))
      (show 0 ≤ C * ε by positivity)
    have halg : V + (∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * ∏ q ∈ Q.primeFactors with q < p, (1 - g q)) -
        ∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
            (linearSieveF (y / Real.log (p : ℝ) - 1) + C * ε * (((y / Real.log (p : ℝ)) /
              (y / Real.log (p : ℝ) - 1)) ^ (1 / 6 : ℝ) *
                linearSievePsiPlus (y / Real.log (p : ℝ) - 1))) =
        V - (∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
            linearSievePhiPlus (y / Real.log (p : ℝ) - 1)) -
        C * ε * ∑ p ∈ Q.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
            (((y / Real.log (p : ℝ)) / (y / Real.log (p : ℝ) - 1)) ^ (1 / 6 : ℝ) *
              linearSievePsiPlus (y / Real.log (p : ℝ) - 1)) := by
      rw [Finset.mul_sum, sub_sub, ← Finset.sum_add_distrib, add_sub_assoc,
        ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [linearSievePhiPlus_apply]; ring
    linarith only [hbuch, hqw, hsum_le, hS1', hS2', halg]
  have hslack : (1 + C₁ + 3 * C₁ / 100) + (994 / 1000) * C ≤ C := by
    have hE : 0 < Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1) := Real.exp_pos _
    have hC_big' : 2000 * (L + C₁ + Real.exp Real.eulerMascheroniConstant + 1) ≤ C := hC_big
    linarith only [hC_big', hL, hC1_pos, Real.exp_pos Real.eulerMascheroniConstant]
  have hnn : 0 ≤ ε * linearSievePsiMinus s * V :=
    mul_nonneg (mul_nonneg heps.le (linearSievePsiMinus_pos (by linarith only [hs2])).le) hV_pos.le
  have hf : 1 - linearSievePhiMinus s = linearSievef s := by rw [linearSievePhiMinus_apply]; ring
  have hmul := mul_le_mul_of_nonneg_right hslack hnn
  have h_id1 : V - ε * linearSievePsiMinus s * V -
      V * (linearSievePhiMinus s + (C₁ + 3 * C₁ / 100) * ε * linearSievePsiMinus s) -
      C * ε * (V * ((994 / 1000) * linearSievePsiMinus s)) =
      (1 - linearSievePhiMinus s) * V -
        ((1 + C₁ + 3 * C₁ / 100) + (994 / 1000) * C) * (ε * linearSievePsiMinus s * V) := by ring
  have h_id2 : (linearSievef s - C * ε * linearSievePsiMinus s) * V =
      linearSievef s * V - C * (ε * linearSievePsiMinus s * V) := by ring
  change (linearSievef s - C * ε * linearSievePsiMinus s) * V ≤
    ∑ d ∈ Q.divisors, linearSieveWeight false Q D d * g d
  rw [h_id2, ← hf]
  linarith only [hcomb, hmul, h_id1]

private lemma rosserIwaniec_large_D_induction {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Q : ℕ), Q.primeFactors.card ≤ n → Squarefree Q →
      ∀ (g : ℕ → ℝ) (z D : ℝ), IsRosserIwaniecDensity Q g L → 2 ≤ z →
        (∀ p ∈ Q.primeFactors, (p : ℝ) < z) → 2 ≤ D →
        let s := Real.log D / Real.log z; let V := ∏ q ∈ Q.primeFactors, (1 - g q)
        (1 ≤ s → ∑ d ∈ Q.divisors, linearSieveWeight true Q D d * g d ≤
          (linearSieveF s + C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiPlus s) * V) ∧
        (2 ≤ s →
          (linearSievef s - C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiMinus s) * V ≤
            ∑ d ∈ Q.divisors, linearSieveWeight false Q D d * g d) := by
  let M₀ : ℝ := (1 + L / Real.log 2) / Real.log 2
  let D₀ : ℝ := max (10 ^ 36 : ℝ) (max ((200 * L) ^ (3 / 2 : ℝ)) (M₀ ^ 6))
  let C₁ : ℝ := 2 * Real.exp (Real.eulerMascheroniConstant + 2 + Real.exp 1)
  let C : ℝ := max (((D₀ * M₀) ^ 2 + 2) * D₀ ^ (1 / 6 : ℝ) * Real.exp (D₀ / Real.log 2))
    (2000 * (L + C₁ + Real.exp Real.eulerMascheroniConstant + 1))
  refine ⟨C, lt_max_of_lt_right (by positivity), fun n ↦ ?_⟩
  induction n with
  | zero =>
    -- Step 1: Base case Q = 1.
    intro Q hcard hQ g z D hri _ _ hD s V
    have hQ1 : Q = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hQ,
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), Finset.prod_empty]
    subst hQ1
    have hsum : ∀ u : Bool, ∑ d ∈ (1 : ℕ).divisors, linearSieveWeight u 1 D d * g d = 1 :=
      fun u ↦ by
        simp [linearSieveWeight_apply, betaSieveWeight_one,
          (isRosserIwaniecDensity_iff.mp hri).2.1.1]
    have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
    refine ⟨fun hs1 ↦ ?_, fun hs2 ↦ ?_⟩
    · rw [hsum true, show V = 1 by simp [V], mul_one]
      have := (one_lt_linearSieveF (zero_lt_one.trans_le hs1)).le
      have := (linearSievePsiPlus_pos (zero_lt_one.trans_le hs1)).le
      have : 0 ≤ C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiPlus s := by positivity
      linarith
    · rw [hsum false, show V = 1 by simp [V], mul_one]
      have := (linearSievef_lt_one s).le
      have := (linearSievePsiMinus_pos (by linarith : 0 < s)).le
      have : 0 ≤ C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiMinus s := by positivity
      linarith
  | succ n ih =>
    -- Step 2: Small-D regime and large-D inductive steps (s ≥ 3, 1 ≤ s < 3, and lower bound s ≥ 2).
    intro Q hcard hQ g z D hri hz hpz hD s V
    by_cases hsm : Real.log D < D₀
    · exact rosserIwaniec_small_D hQ hri hz hpz hD (le_max_left _ _) hsm (le_max_left _ _)
    push Not at hsm
    have h36 : (10 ^ 36 : ℝ) ≤ Real.log D := (le_max_left _ _).trans hsm
    have hDL : (200 * L) ^ (3 / 2 : ℝ) ≤ Real.log D :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hsm
    have hDM : M₀ ^ 6 ≤ Real.log D := ((le_max_right _ _).trans (le_max_right _ _)).trans hsm
    have hC_big : 2000 * (L + C₁ + Real.exp Real.eulerMascheroniConstant + 1) ≤ C :=
      le_max_right _ _
    have hge3 : ∀ {Q₁ : ℕ} {z₁ : ℝ}, Q₁ ∣ Q → 2 ≤ z₁ → (∀ p ∈ Q₁.primeFactors, (p : ℝ) < z₁) →
        3 ≤ Real.log D / Real.log z₁ →
        ∑ d ∈ Q₁.divisors, linearSieveWeight true Q₁ D d * g d ≤
          (linearSieveF (Real.log D / Real.log z₁) +
            (996 / 1000) * C * (Real.log D) ^ (-(1 / 6 : ℝ)) *
              linearSievePsiPlus (Real.log D / Real.log z₁)) *
            ∏ q ∈ Q₁.primeFactors, (1 - g q) := fun {Q₁ z₁} hQ₁ hz₁ hpz₁ hs3 ↦
      rosserIwaniec_true_ge3_step hL hC_big
        ((Finset.card_le_card (Nat.primeFactors_mono hQ₁ hQ.ne_zero)).trans hcard)
        (hQ.squarefree_of_dvd hQ₁) (hri.mono_dvd hQ₁ hQ.ne_zero) hz₁ hpz₁ hD h36 hDL hDM hs3
        (fun Q' hc hQ' z' D' hr hz' hp' hD' hs' ↦ (ih Q' hc hQ' g z' D' hr hz' hp' hD').2 hs')
    refine ⟨fun hs1 ↦ ?_, fun hs2 ↦ rosserIwaniec_false_step hL hC_big hcard hQ hri hz hpz hD
      h36 hDL hDM hs2 (fun Q' hc hQ' z' D' hr hz' hp' hD' hs' ↦
        (ih Q' hc hQ' g z' D' hr hz' hp' hD').1 hs')⟩
    by_cases hs3 : 3 ≤ s
    · have hA := hge3 dvd_rfl hz hpz hs3
      have hV_nn : 0 ≤ V := Finset.prod_nonneg fun q hq ↦
        sub_nonneg.mpr ((isRosserIwaniecDensity_iff.mp hri).2.2.1 q hq).2.le
      have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
      have hp_nn := (linearSievePsiPlus_pos (by linarith : 0 < s)).le
      have hnn : 0 ≤ C * (Real.log D) ^ (-(1 / 6 : ℝ)) * linearSievePsiPlus s * V := by positivity
      linarith
    · exact rosserIwaniec_true_lt3_step hL hC_big hQ hri hz hpz hD h36 hDL hDM hs1
        (not_le.mp hs3) hge3

/-! ### Uniform Jurkat–Richert Bounds for Linear Sieve Weights -/

private lemma one_lt_of_rpow_eq {z s D : ℝ} (hz : 2 ≤ z) (hs : 1 ≤ s) (hD : z ^ s = D) : 1 < D :=
  hD ▸ Real.one_lt_rpow (by linarith) (by linarith)

private lemma le_of_rpow_eq {z s D : ℝ} (hz : 2 ≤ z) (hs : 1 ≤ s) (hD : z ^ s = D) : z ≤ D := by
  rw [← hD]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hz]) hs

private lemma two_le_of_rpow_eq {z s D : ℝ} (hz : 2 ≤ z) (hs : 1 ≤ s) (hD : z ^ s = D) : 2 ≤ D :=
  hz.trans (le_of_rpow_eq hz hs hD)

private lemma log_div_log_eq_of_rpow_eq {z s D : ℝ} (hz : 2 ≤ z) (hD : z ^ s = D) :
    Real.log D / Real.log z = s := by
  rw [← hD, Real.log_rpow (by linarith), mul_div_cancel_right₀ _ (Real.log_pos (by linarith)).ne']

/-- Uniform Rosser–Iwaniec / Jurkat–Richert upper bound for linear sieve weights ($\beta = 2$). -/
theorem exists_sum_divisors_linearSieveWeight_true_mul_le {L : ℝ} (hL : 1 ≤ L) :
    ∃ C > 0, ∀ {P : ℕ}, Squarefree P → ∀ {g : ℕ → ℝ} {z s D : ℝ},
      Nat.IsRosserIwaniecDensity P g L → 2 ≤ z → (∀ p ∈ P.primeFactors, (p : ℝ) < z) →
      1 ≤ s → z ^ s = D →
      ∑ d ∈ P.divisors, Nat.linearSieveWeight true P D d * g d ≤
        (Nat.linearSieveF s + C * Real.exp (-s) * (Real.log D) ^ (-(1 / 6 : ℝ))) *
          ∏ p ∈ P.primeFactors, (1 - g p) := by
  obtain ⟨C, hC, hind⟩ := rosserIwaniec_large_D_induction hL
  refine ⟨C, hC, fun {P} hP {g z s D} hri hz hpz hs hD ↦ ?_⟩
  have hD2 : 2 ≤ D := two_le_of_rpow_eq hz hs hD
  have hs_eq : Real.log D / Real.log z = s := log_div_log_eq_of_rpow_eq hz hD
  have h1 := (hind P.primeFactors.card P le_rfl hP g z D hri hz hpz hD2).1 (hs_eq.symm ▸ hs)
  rw [hs_eq] at h1
  have hV_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - g p) := Finset.prod_nonneg fun p hp ↦
    sub_nonneg.mpr ((isRosserIwaniecDensity_iff.mp hri).2.2.1 p hp).2.le
  have hmul := mul_le_mul_of_nonneg_left (linearSievePsiPlus_le_exp_neg hs)
    (show 0 ≤ C * (Real.log D) ^ (-(1 / 6 : ℝ)) by
      have : 0 ≤ (Real.log D) ^ (-(1 / 6 : ℝ)) :=
        (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).le
      positivity)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hV_nn)

/-- Uniform Rosser–Iwaniec / Jurkat–Richert lower bound for linear sieve weights ($\beta = 2$). -/
theorem exists_le_sum_divisors_linearSieveWeight_false_mul {L : ℝ} (hL : 1 ≤ L) :
    ∃ C > 0, ∀ {P : ℕ}, Squarefree P → ∀ {g : ℕ → ℝ} {z s D : ℝ},
      Nat.IsRosserIwaniecDensity P g L → 2 ≤ z → (∀ p ∈ P.primeFactors, (p : ℝ) < z) →
      2 ≤ s → z ^ s = D →
      (Nat.linearSievef s - C * Real.exp (-s) * (Real.log D) ^ (-(1 / 6 : ℝ))) *
          ∏ p ∈ P.primeFactors, (1 - g p) ≤
        ∑ d ∈ P.divisors, Nat.linearSieveWeight false P D d * g d := by
  obtain ⟨C, hC, hind⟩ := rosserIwaniec_large_D_induction hL
  refine ⟨2 * C, by positivity, fun {P} hP {g z s D} hri hz hpz hs hD ↦ ?_⟩
  have hD2 : 2 ≤ D := two_le_of_rpow_eq hz (by linarith) hD
  have hs_eq : Real.log D / Real.log z = s := log_div_log_eq_of_rpow_eq hz hD
  have h1 := (hind P.primeFactors.card P le_rfl hP g z D hri hz hpz hD2).2 (hs_eq.symm ▸ hs)
  rw [hs_eq] at h1
  have hV_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - g p) := Finset.prod_nonneg fun p hp ↦
    sub_nonneg.mpr ((isRosserIwaniecDensity_iff.mp hri).2.2.1 p hp).2.le
  have hmul := mul_le_mul_of_nonneg_left
    (linearSievePsiMinus_le_two_mul_exp_neg (by linarith : 1 ≤ s))
    (show 0 ≤ C * (Real.log D) ^ (-(1 / 6 : ℝ)) by
      have : 0 ≤ (Real.log D) ^ (-(1 / 6 : ℝ)) :=
        (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).le
      positivity)
  exact (mul_le_mul_of_nonneg_right (by linarith) hV_nn).trans h1

/-! ### Uniform Jurkat–Richert Bounds for Sifted Interval Sums and `BoundingSieve` -/

private lemma sum_Icc_mul_sum_divisors_gcd_eq_add {P M N : ℕ} (hP0 : P ≠ 0)
    (a g w : ℕ → ℝ) (X : ℝ) :
    ∑ n ∈ Finset.Icc M N, a n * ∑ d ∈ (Nat.gcd n P).divisors, w d =
      X * (∑ d ∈ P.divisors, w d * g d) +
        ∑ d ∈ P.divisors, w d * ((∑ n ∈ Finset.Icc M N with d ∣ n, a n) - g d * X) := by
  have hswap : ∑ n ∈ Finset.Icc M N, a n * ∑ d ∈ (Nat.gcd n P).divisors, w d =
      ∑ d ∈ P.divisors, w d * ∑ n ∈ Finset.Icc M N with d ∣ n, a n := by
    trans ∑ n ∈ Finset.Icc M N, ∑ d ∈ P.divisors, if d ∣ n then a n * w d else 0
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      rw [← Nat.divisors_filter_dvd_of_dvd hP0 (Nat.gcd_dvd_right n P)]
      ext x; simp +contextual [Nat.dvd_gcd_iff]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

private lemma sum_filter_linearSieveWeight_mul_le_abs (upper : Bool) (P : ℕ) (D : ℝ) (f : ℕ → ℝ) :
    ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), linearSieveWeight upper P D d * f d ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |f d| :=
  Finset.sum_le_sum fun d _ ↦ (le_abs_self _).trans
    ((abs_mul (linearSieveWeight upper P D d) _).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) (abs_linearSieveWeight_le_one _ _ _ _)))

private lemma neg_sum_abs_le_sum_filter_linearSieveWeight_mul (upper : Bool) (P : ℕ) (D : ℝ)
    (f : ℕ → ℝ) :
    -(∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |f d|) ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
        linearSieveWeight upper P D d * f d := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have habs := (abs_mul (linearSieveWeight upper P D d) (f d)).le.trans
    (mul_le_of_le_one_left (abs_nonneg _) (abs_linearSieveWeight_le_one _ _ _ _))
  linarith [(abs_le.mp habs).1]

/-- Uniform Rosser–Iwaniec / Jurkat–Richert linear sieve upper bound on interval sifted sums
over $[M, N] \cap \mathbb{N}$. -/
theorem exists_siftedSum_Icc_le_linearSieve_upper {L : ℝ} (hL : 1 ≤ L) :
    ∃ C > 0, ∀ {P M N : ℕ}, Squarefree P → ∀ {a g : ℕ → ℝ},
      (∀ n ∈ Finset.Icc M N, 0 ≤ a n) → ∀ {X z s D : ℝ}, 0 ≤ X →
      Nat.IsRosserIwaniecDensity P g L → 2 ≤ z → (∀ p ∈ P.primeFactors, (p : ℝ) < z) →
      1 ≤ s → z ^ s = D →
      (Finset.Icc M N).siftedSum a (Nat.gcd · P) ≤
        X * (Nat.linearSieveF s + C * Real.exp (-s) * (Real.log D) ^ (-(1 / 6 : ℝ))) *
            (∏ p ∈ P.primeFactors, (1 - g p)) +
          ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
            |(∑ n ∈ Finset.Icc M N with d ∣ n, a n) - g d * X| := by
  obtain ⟨C, hC, hwt⟩ := exists_sum_divisors_linearSieveWeight_true_mul_le hL
  refine ⟨C, hC, fun {P M N} hP {a g} ha {X z s D} hX hri hz hpz hs hD ↦ ?_⟩
  have hD1 : 1 < D := one_lt_of_rpow_eq hz hs hD
  let w := Nat.linearSieveWeight true P D
  have hsift : (Finset.Icc M N).siftedSum a (Nat.gcd · P) ≤
      ∑ n ∈ Finset.Icc M N, a n * ∑ d ∈ (Nat.gcd n P).divisors, w d := by
    rw [Finset.siftedSum_eq_sum_mul_ite]
    refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (ha n hn)
    simpa only [Nat.Coprime] using Nat.le_sum_divisors_gcd_linearSieveWeight_true hP D n
  rw [sum_Icc_mul_sum_divisors_gcd_eq_add hP.ne_zero a g w X,
    Nat.sum_divisors_linearSieveWeight_true_eq_filter_lt hD1
      fun d ↦ (∑ n ∈ Finset.Icc M N with d ∣ n, a n) - g d * X] at hsift
  have hmain := mul_le_mul_of_nonneg_left (hwt hP hri hz hpz hs hD) hX
  have hrem := sum_filter_linearSieveWeight_mul_le_abs true P D
    fun d ↦ (∑ n ∈ Finset.Icc M N with d ∣ n, a n) - g d * X
  linarith

/-- Uniform Rosser–Iwaniec / Jurkat–Richert linear sieve lower bound on interval sifted sums
over $[M, N] \cap \mathbb{N}$. -/
theorem exists_linearSieve_lower_le_siftedSum_Icc {L : ℝ} (hL : 1 ≤ L) :
    ∃ C > 0, ∀ {P M N : ℕ}, Squarefree P → ∀ {a g : ℕ → ℝ},
      (∀ n ∈ Finset.Icc M N, 0 ≤ a n) → ∀ {X z s D : ℝ}, 0 ≤ X →
      Nat.IsRosserIwaniecDensity P g L → 2 ≤ z → (∀ p ∈ P.primeFactors, (p : ℝ) < z) →
      1 ≤ s → z ^ s = D →
      X * (Nat.linearSievef s - C * Real.exp (-s) * (Real.log D) ^ (-(1 / 6 : ℝ))) *
          (∏ p ∈ P.primeFactors, (1 - g p)) -
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
          |(∑ n ∈ Finset.Icc M N with d ∣ n, a n) - g d * X| ≤
        (Finset.Icc M N).siftedSum a (Nat.gcd · P) := by
  obtain ⟨C, hC, hwt⟩ := exists_le_sum_divisors_linearSieveWeight_false_mul hL
  refine ⟨C, hC, fun {P M N} hP {a g} ha {X z s D} hX hri hz hpz hs hD ↦ ?_⟩
  by_cases hs2 : 2 ≤ s
  · have hD1 : 1 < D := one_lt_of_rpow_eq hz hs hD
    have hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D := fun p hp ↦
      (hpz p hp).trans_le (le_of_rpow_eq hz hs hD)
    let w := Nat.linearSieveWeight false P D
    have hsift : ∑ n ∈ Finset.Icc M N, a n * ∑ d ∈ (Nat.gcd n P).divisors, w d ≤
        (Finset.Icc M N).siftedSum a (Nat.gcd · P) := by
      rw [Finset.siftedSum_eq_sum_mul_ite]
      refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (ha n hn)
      simpa only [Nat.Coprime] using Nat.sum_divisors_gcd_linearSieveWeight_false_le hP D n
    rw [sum_Icc_mul_sum_divisors_gcd_eq_add hP.ne_zero a g w X,
      Nat.sum_divisors_linearSieveWeight_false_eq_filter_lt hP.ne_zero hD1 hpD
        fun d ↦ (∑ n ∈ Finset.Icc M N with d ∣ n, a n) - g d * X] at hsift
    have hmain := mul_le_mul_of_nonneg_left (hwt hP hri hz hpz hs2 hD) hX
    have hrem := neg_sum_abs_le_sum_filter_linearSieveWeight_mul false P D
      fun d ↦ (∑ n ∈ Finset.Icc M N with d ∣ n, a n) - g d * X
    linarith
  · push Not at hs2
    rw [Nat.linearSievef_of_le_two hs2.le, zero_sub]
    have hsift_nn : 0 ≤ (Finset.Icc M N).siftedSum a (Nat.gcd · P) := by
      rw [Finset.siftedSum_eq_sum_mul_ite]
      exact Finset.sum_nonneg fun n hn ↦ mul_nonneg (ha n hn) (by split_ifs <;> norm_num)
    have hV_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - g p) := Finset.prod_nonneg fun p hp ↦
      sub_nonneg.mpr ((Nat.isRosserIwaniecDensity_iff.mp hri).2.2.1 p hp).2.le
    have hD2 : 2 ≤ D := two_le_of_rpow_eq hz hs hD
    have hrp_nn : 0 ≤ (Real.log D) ^ (-(1 / 6 : ℝ)) :=
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).le
    have hrem_nn : 0 ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
        |(∑ n ∈ Finset.Icc M N with d ∣ n, a n) - g d * X| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hterm_nn : 0 ≤ X * (C * Real.exp (-s) * (Real.log D) ^ (-(1 / 6 : ℝ))) *
        ∏ p ∈ P.primeFactors, (1 - g p) := by positivity
    linarith

/-- Uniform Rosser–Iwaniec / Jurkat–Richert linear sieve upper bound on `BoundingSieve`. -/
theorem exists_siftedSum_le_linearSieve_upper {L : ℝ} (hL : 1 ≤ L) :
    ∃ C > 0, ∀ (bs : BoundingSieve), 0 ≤ bs.totalMass → ∀ {z s D : ℝ},
      Nat.IsRosserIwaniecDensity bs.prodPrimes bs.nu L → 2 ≤ z →
      (∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z) → 1 ≤ s → z ^ s = D →
      bs.siftedSum ≤
        bs.totalMass * (Nat.linearSieveF s + C * Real.exp (-s) * (Real.log D) ^ (-(1 / 6 : ℝ))) *
            (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) +
          ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| := by
  obtain ⟨C, hC, hwt⟩ := exists_sum_divisors_linearSieveWeight_true_mul_le hL
  refine ⟨C, hC, fun bs hX {z s D} hri hz hpz hs hD ↦ ?_⟩
  have hD1 : 1 < D := one_lt_of_rpow_eq hz hs hD
  let w := Nat.linearSieveWeight true bs.prodPrimes D
  have h1 := bs.siftedSum_le_mainSum_errSum_of_upperMoebius w
    (Nat.isUpperMoebius_linearSieveWeight_true bs.prodPrimes_squarefree D)
  have hmain := mul_le_mul_of_nonneg_left
    (show bs.mainSum w ≤ _ from hwt bs.prodPrimes_squarefree hri hz hpz hs hD) hX
  have herr : bs.errSum w ≤
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| := by
    rw [BoundingSieve.errSum, show ∑ d ∈ bs.prodPrimes.divisors, |w d| * |bs.rem d| =
      ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |w d| * |bs.rem d| from
      (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ by
        have hle : D ≤ (d : ℝ) := le_of_not_gt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
        dsimp only [w]; rw [Nat.linearSieveWeight_true_eq_zero_of_le hD1 hle,
          abs_zero, zero_mul]).symm]
    exact Finset.sum_le_sum fun d _ ↦
      mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_linearSieveWeight_le_one _ _ _ _)
  linarith

/-- Uniform Rosser–Iwaniec / Jurkat–Richert linear sieve lower bound on `BoundingSieve`. -/
theorem exists_linearSieve_lower_le_siftedSum {L : ℝ} (hL : 1 ≤ L) :
    ∃ C > 0, ∀ (bs : BoundingSieve), 0 ≤ bs.totalMass → ∀ {z s D : ℝ},
      Nat.IsRosserIwaniecDensity bs.prodPrimes bs.nu L → 2 ≤ z →
      (∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z) → 1 ≤ s → z ^ s = D →
      bs.totalMass * (Nat.linearSievef s - C * Real.exp (-s) * (Real.log D) ^ (-(1 / 6 : ℝ))) *
          (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) -
        ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| ≤
        bs.siftedSum := by
  obtain ⟨C, hC, hwt⟩ := exists_le_sum_divisors_linearSieveWeight_false_mul hL
  refine ⟨C, hC, fun bs hX {z s D} hri hz hpz hs hD ↦ ?_⟩
  by_cases hs2 : 2 ≤ s
  · have hD1 : 1 < D := one_lt_of_rpow_eq hz hs hD
    have hpD : ∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < D := fun p hp ↦
      (hpz p hp).trans_le (le_of_rpow_eq hz hs hD)
    let w := Nat.linearSieveWeight false bs.prodPrimes D
    have hsift : ∑ d ∈ bs.prodPrimes.divisors, w d * bs.multSum d ≤ bs.siftedSum := by
      have heq : ∑ d ∈ bs.prodPrimes.divisors, w d * bs.multSum d =
          ∑ n ∈ bs.support, bs.weights n * ∑ d ∈ (Nat.gcd n bs.prodPrimes).divisors, w d := by
        trans ∑ n ∈ bs.support, ∑ d ∈ bs.prodPrimes.divisors,
          if d ∣ n then bs.weights n * w d else 0
        · rw [Finset.sum_comm]
          simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]
        · simp_rw [Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr (by
            rw [← Nat.divisors_filter_dvd_of_dvd bs.prodPrimes_ne_zero (Nat.gcd_dvd_right _ _)]
            ext x; simp +contextual [Nat.dvd_gcd_iff]) fun _ _ ↦ rfl
      rw [heq, bs.siftedSum_eq_sum_support_mul_ite]
      refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (bs.weights_nonneg n)
      simpa only [Nat.Coprime, Nat.gcd_comm] using
        Nat.sum_divisors_gcd_linearSieveWeight_false_le bs.prodPrimes_squarefree D n
    have hsplit : ∑ d ∈ bs.prodPrimes.divisors, w d * bs.multSum d =
        bs.totalMass * (∑ d ∈ bs.prodPrimes.divisors, w d * bs.nu d) +
          ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), w d * bs.rem d := by
      rw [← Nat.sum_divisors_linearSieveWeight_false_eq_filter_lt bs.prodPrimes_ne_zero hD1 hpD
        bs.rem, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [BoundingSieve.rem]; ring
    have hmain := mul_le_mul_of_nonneg_left
      (hwt bs.prodPrimes_squarefree hri hz hpz hs2 hD) hX
    have hrem := neg_sum_abs_le_sum_filter_linearSieveWeight_mul false bs.prodPrimes D bs.rem
    linarith
  · push Not at hs2
    rw [Nat.linearSievef_of_le_two hs2.le, zero_sub]
    have hsift_nn : 0 ≤ bs.siftedSum := by
      rw [bs.siftedSum_eq_sum_support_mul_ite]
      exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (bs.weights_nonneg n) (by split_ifs <;> norm_num)
    have hV_nn : 0 ≤ ∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p) := Finset.prod_nonneg
      fun p hp ↦ sub_nonneg.mpr ((Nat.isRosserIwaniecDensity_iff.mp hri).2.2.1 p hp).2.le
    have hD2 : 2 ≤ D := two_le_of_rpow_eq hz hs hD
    have hrp_nn : 0 ≤ (Real.log D) ^ (-(1 / 6 : ℝ)) :=
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).le
    have hrem_nn : 0 ≤ ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hterm_nn : 0 ≤ bs.totalMass * (C * Real.exp (-s) * (Real.log D) ^ (-(1 / 6 : ℝ))) *
        ∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p) := by positivity
    linarith

end PaperLib.NumberTheory.Sieve
