/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs

import Mathlib.Tactic

/-!
# Quadratic Diagonalization and Optimal Weights in the Selberg $\Lambda^2$ Sieve

This module develops Selberg's exact Möbius diagonalization, bilinear polarization, completion of
squares, and unique global minimizer theorem for the quadratic form `selbergQuadForm P D z` over
any `SelbergDensity P` and truncation level `z : ℝ` (Friedlander–Iwaniec, *Opera de Cribro*,
Chapter 7, Theorem 7.1):

1. **Bilinear polarization and exact Möbius diagonalization**:
   `selbergBilinearForm`, `selbergBilinearForm_eq_sum_mobiusCoord`, `selbergQuadForm_polarization`,
   `selbergQuadForm_eq_sum_mobiusCoord_sq`, `selbergQuadForm_nonneg`, and
   `selbergQuadForm_eq_zero_iff`.
2. **Completion of squares and global lower bound `(selbergSumG P D z)⁻¹`**:
   `selbergQuadExcess`, `selbergQuadExcess_nonneg`, `selbergQuadExcess_eq_zero_iff`,
   `selbergQuadForm_eq_inv_sumG_add_sq`, and `inv_selbergSumG_le_selbergQuadForm`.
3. **Attainment, Euler–Lagrange orthogonality, and uniqueness of `selbergOptWeight`**:
   `selbergOptWeight_support`, `selbergOptWeight_one`, `selbergMobiusCoord_selbergOptWeight`,
   `selbergQuadExcess_selbergOptWeight`, `selbergQuadForm_selbergOptWeight`,
   `selbergBilinearForm_selbergOptWeight_right`, and `selbergQuadForm_eq_inv_sumG_iff_eq_optWeight`.
4. **Classical base cases (`1 ≤ z < 2` and `P = 6, z = 6`) and hypothesis sharpness**:
   `selbergQuadForm_ite_one`, `selbergBilinearForm_ite_one_left`, `selbergOptWeight_of_lt_two`,
   `selbergOptWeight_six_reciprocal`, `selbergQuadForm_six_reciprocal`,
   `selbergQuadForm_strict_gt_of_ne_optWeight`, and `selbergQuadForm_zero_lt_inv_sumG_without_norm`.

## Main declarations

* `ProgressionSieve.selbergBilinearForm`, `selbergBilinearForm_eq_sum_mobiusCoord`,
  `selbergQuadForm_eq_sum_mobiusCoord_sq`, `selbergQuadForm_nonneg`, `selbergQuadForm_eq_zero_iff`.
* `ProgressionSieve.selbergQuadExcess`, `selbergQuadForm_eq_inv_sumG_add_sq`,
  `inv_selbergSumG_le_selbergQuadForm`.
* `ProgressionSieve.selbergOptWeight_support`, `selbergOptWeight_one`,
  `selbergMobiusCoord_selbergOptWeight`, `selbergQuadForm_selbergOptWeight`,
  `selbergQuadForm_eq_inv_sumG_iff_eq_optWeight`.
* `ProgressionSieve.selbergOptWeight_of_lt_two`, `selbergOptWeight_six_reciprocal`,
  `selbergQuadForm_six_reciprocal`, `selbergQuadForm_strict_gt_of_ne_optWeight`,
  `selbergQuadForm_zero_lt_inv_sumG_without_norm`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### Local Definitional Bridges and Multiplicative Kernel Helpers -/

private lemma ow_normDensity_def {P : ℕ} (D : SelbergDensity P) (d : ℕ) :
    normDensity D d = D.g d / D.g 1 :=
  rfl

private lemma ow_recipExcess_def {P : ℕ} (D : SelbergDensity P) (r : ℕ) :
    recipExcess D r = ∏ p ∈ r.primeFactors, (D.g 1 - D.g p) / D.g p :=
  rfl

private lemma ow_selbergSumG_def (P : ℕ) (D : SelbergDensity P) (z : ℝ) :
    selbergSumG P D z = ∑ r ∈ selbergSupport P z, (recipExcess D r)⁻¹ :=
  rfl

private lemma ow_selbergQuadForm_def
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P D z lam =
      ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1) :=
  rfl

private lemma ow_selbergMobiusCoord_def
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) (r : ℕ) :
    selbergMobiusCoord P D z lam r =
      (ArithmeticFunction.moebius r : ℝ) * recipExcess D r *
        ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d * normDensity D d :=
  rfl

private lemma ow_selbergOptWeight_def
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    selbergOptWeight P D z d =
      if d ∈ selbergSupport P z then
        (ArithmeticFunction.moebius d : ℝ) / (normDensity D d * selbergSumG P D z) *
          ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹
      else 0 :=
  rfl

private lemma ow_selbergSupport_dvd_closed {P : ℕ} {z : ℝ} {d r : ℕ}
    (hd : d ∈ selbergSupport P z) (hr : r ∣ d) :
    r ∈ selbergSupport P z := by
  rw [mem_selbergSupport_iff] at hd ⊢
  rcases hd with ⟨⟨hd1, hdz⟩, hd_sq, hdP⟩
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
  exact ⟨⟨Nat.pos_of_dvd_of_pos hr hd_pos, le_trans (Nat.le_of_dvd hd_pos hr) hdz⟩,
    hd_sq.squarefree_of_dvd hr, dvd_trans hr hdP⟩

private lemma ow_normDensity_mul_coprime {P : ℕ} (D : SelbergDensity P) {m n : ℕ}
    (hm_sq : Squarefree m) (hn_sq : Squarefree n)
    (hmP : m ∣ P) (hnP : n ∣ P) (hmn : Nat.Coprime m n) :
    normDensity D (m * n) = normDensity D m * normDensity D n := by
  rw [ow_normDensity_def, ow_normDensity_def, ow_normDensity_def]
  have h1 : D.g 1 ≠ 0 := D.g_one_pos.ne'
  have hmul : D.g (m * n) * D.g 1 = D.g m * D.g n :=
    D.mul_coprime hm_sq hn_sq hmP hnP hmn
  field_simp [h1]
  linarith

private lemma ow_normDensity_eq_prod_primeFactors {P : ℕ} (D : SelbergDensity P) :
    ∀ d : ℕ, Squarefree d → d ∣ P →
      normDensity D d = ∏ p ∈ d.primeFactors, normDensity D p := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd_sq hdP
    have hd_ne : d ≠ 0 := hd_sq.ne_zero
    by_cases hd1 : d = 1
    · subst hd1
      rw [normDensity_one, Nat.primeFactors_one, Finset.prod_empty]
    · set p : ℕ := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      set k : ℕ := d / p
      have hpk : p * k = d := Nat.mul_div_cancel' hp_dvd
      have hk_lt : k < d := Nat.div_lt_self (by omega) hp.one_lt
      have hsq_pk : Squarefree (p * k) := hpk.symm ▸ hd_sq
      rcases Nat.squarefree_mul_iff.mp hsq_pk with ⟨hcop, hp_sq, hk_sq⟩
      have hpP : p ∣ P := dvd_trans hp_dvd hdP
      have hk_dvd : k ∣ d := ⟨p, by rw [mul_comm, hpk]⟩
      have hkP : k ∣ P := dvd_trans hk_dvd hdP
      rw [← hpk, ow_normDensity_mul_coprime D hp_sq hk_sq hpP hkP hcop, ih k hk_lt hk_sq hkP]
      rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors,
        hp.primeFactors, Finset.prod_singleton]

private lemma ow_normDensity_pos {P : ℕ} (D : SelbergDensity P) {d : ℕ}
    (hd_sq : Squarefree d) (hdP : d ∣ P) :
    0 < normDensity D d := by
  rw [ow_normDensity_eq_prod_primeFactors D d hd_sq hdP]
  refine Finset.prod_pos fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpP : p ∣ P := dvd_trans (Nat.dvd_of_mem_primeFactors hp_mem) hdP
  rw [ow_normDensity_def]
  exact div_pos (D.prime_pos hp hpP) D.g_one_pos

private lemma ow_recipExcess_pos {P : ℕ} (D : SelbergDensity P) {r : ℕ}
    (_hr_sq : Squarefree r) (hrP : r ∣ P) :
    0 < recipExcess D r := by
  rw [ow_recipExcess_def]
  refine Finset.prod_pos fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpP : p ∣ P := dvd_trans (Nat.dvd_of_mem_primeFactors hp_mem) hrP
  exact div_pos (sub_pos.mpr (D.prime_lt_one hp hpP)) (D.prime_pos hp hpP)

private lemma ow_recipExcess_mul_coprime {P : ℕ} (D : SelbergDensity P) {m n : ℕ}
    (hmn : Nat.Coprime m n) :
    recipExcess D (m * n) = recipExcess D m * recipExcess D n := by
  rw [ow_recipExcess_def, ow_recipExcess_def, ow_recipExcess_def,
    Nat.Coprime.primeFactors_mul hmn, Finset.prod_union hmn.disjoint_primeFactors]

private lemma ow_one_le_selbergSumG (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ selbergSumG P D z := by
  rw [ow_selbergSumG_def]
  have h1_mem : 1 ∈ selbergSupport P z := one_mem_selbergSupport P hz
  have h_nonneg : ∀ r ∈ selbergSupport P z, (0 : ℝ) ≤ (recipExcess D r)⁻¹ := by
    intro r hr
    rw [mem_selbergSupport_iff] at hr
    exact inv_nonneg.mpr (ow_recipExcess_pos D hr.2.1 hr.2.2).le
  simpa [recipExcess_one] using Finset.single_le_sum h_nonneg h1_mem

private lemma ow_selbergSumG_pos (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    0 < selbergSumG P D z :=
  lt_of_lt_of_le zero_lt_one (ow_one_le_selbergSumG P D hz)

private lemma ow_inv_normDensity_eq_sum_recipExcess {P : ℕ} (D : SelbergDensity P) {d : ℕ}
    (hd_sq : Squarefree d) (hdP : d ∣ P) :
    (normDensity D d)⁻¹ = ∑ r ∈ d.divisors, recipExcess D r := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun r ↦ if r = 0 then 0 else recipExcess D r, ite_eq_left rfl⟩
  have hf_mult : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨?_, fun {m n} hm hn hmn ↦ ?_⟩
    · change (if (1 : ℕ) = 0 then (0 : ℝ) else recipExcess D 1) = 1
      rw [ite_eq_right one_ne_zero, recipExcess_one]
    · have hmn_ne : m * n ≠ 0 := mul_ne_zero hm hn
      change (if m * n = 0 then 0 else recipExcess D (m * n)) =
        (if m = 0 then 0 else recipExcess D m) * (if n = 0 then 0 else recipExcess D n)
      rw [ite_eq_right hmn_ne, ite_eq_right hm, ite_eq_right hn]
      exact ow_recipExcess_mul_coprime D hmn
  have hprod : ∏ p ∈ d.primeFactors, (1 + f p) = ∑ r ∈ d.divisors, f r :=
    hf_mult.prodPrimeFactors_one_add_of_squarefree hd_sq
  have hrhs : (∑ r ∈ d.divisors, f r) = ∑ r ∈ d.divisors, recipExcess D r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    change (if r = 0 then 0 else recipExcess D r) = recipExcess D r
    exact ite_eq_right (Nat.pos_of_mem_divisors hr).ne'
  have hlhs : (∏ p ∈ d.primeFactors, (1 + f p)) = (normDensity D d)⁻¹ := by
    rw [ow_normDensity_eq_prod_primeFactors D d hd_sq hdP, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp_mem ↦ ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpP : p ∣ P := dvd_trans (Nat.dvd_of_mem_primeFactors hp_mem) hdP
    have hfp : f p = (D.g 1 - D.g p) / D.g p := by
      change (if p = 0 then 0 else recipExcess D p) = (D.g 1 - D.g p) / D.g p
      rw [ite_eq_right hp.ne_zero, ow_recipExcess_def, hp.primeFactors, Finset.prod_singleton]
    have hgp_ne : D.g p ≠ 0 := (D.prime_pos hp hpP).ne'
    have hg1_ne : D.g 1 ≠ 0 := D.g_one_pos.ne'
    rw [hfp, ow_normDensity_def]
    field_simp [hgp_ne, hg1_ne]
    ring
  rw [← hlhs, hprod, hrhs]

private lemma ow_lcm_normDensity_eq {P : ℕ} (D : SelbergDensity P) {z : ℝ} {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ selbergSupport P z) (hd₂ : d₂ ∈ selbergSupport P z) :
    D.g (Nat.lcm d₁ d₂) / D.g 1 =
      normDensity D d₁ * normDensity D d₂ *
        ∑ r ∈ (selbergSupport P z).filter (fun r ↦ r ∣ d₁ ∧ r ∣ d₂), recipExcess D r := by
  rw [← ow_normDensity_def]
  rcases mem_selbergSupport_iff.mp hd₁ with ⟨⟨hd₁_ge, _⟩, hd₁_sq, hd₁P⟩
  rcases mem_selbergSupport_iff.mp hd₂ with ⟨⟨hd₂_ge, _⟩, hd₂_sq, hd₂P⟩
  have hd₁_pos : 0 < d₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one hd₁_ge
  have hd₂_pos : 0 < d₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one hd₂_ge
  set m : ℕ := Nat.gcd d₁ d₂
  set a : ℕ := d₁ / m
  set b : ℕ := d₂ / m
  have hm_dvd₁ : m ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hm_dvd₂ : m ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  have hm_pos : 0 < m := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
  have hma : m * a = d₁ := Nat.mul_div_cancel' hm_dvd₁
  have hmb : m * b = d₂ := Nat.mul_div_cancel' hm_dvd₂
  rcases Nat.squarefree_mul_iff.mp (hma.symm ▸ hd₁_sq) with ⟨hcop_ma, hm_sq, ha_sq⟩
  rcases Nat.squarefree_mul_iff.mp (hmb.symm ▸ hd₂_sq) with ⟨hcop_mb, _, hb_sq⟩
  have hb_dvd₂ : b ∣ d₂ := ⟨m, by rw [mul_comm, hmb]⟩
  have hcop_ab : Nat.Coprime a b :=
    (Nat.coprime_div_gcd_of_squarefree hd₁_sq).coprime_dvd_right hb_dvd₂
  have hcop_m_ab : Nat.Coprime m (a * b) := Nat.Coprime.mul_right hcop_ma hcop_mb
  have hab_sq : Squarefree (a * b) := (Nat.squarefree_mul hcop_ab).mpr ⟨ha_sq, hb_sq⟩
  have hmP : m ∣ P := dvd_trans hm_dvd₁ hd₁P
  have haP : a ∣ P := dvd_trans ⟨m, by rw [mul_comm, hma]⟩ hd₁P
  have hbP : b ∣ P := dvd_trans hb_dvd₂ hd₂P
  have habP : a * b ∣ P := hcop_ab.mul_dvd_of_dvd_of_dvd haP hbP
  have hlcm_eq : Nat.lcm d₁ d₂ = m * (a * b) := by
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    calc m * Nat.lcm d₁ d₂
        = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
      _ = (m * a) * (m * b) := by rw [hma, hmb]
      _ = m * (m * (a * b)) := by ring
  have h_lcm_dens :
      normDensity D (Nat.lcm d₁ d₂) = normDensity D m * (normDensity D a * normDensity D b) := by
    rw [hlcm_eq, ow_normDensity_mul_coprime D hm_sq hab_sq hmP habP hcop_m_ab,
      ow_normDensity_mul_coprime D ha_sq hb_sq haP hbP hcop_ab]
  have hd₁_dens : normDensity D d₁ = normDensity D m * normDensity D a := by
    rw [← hma, ow_normDensity_mul_coprime D hm_sq ha_sq hmP haP hcop_ma]
  have hd₂_dens : normDensity D d₂ = normDensity D m * normDensity D b := by
    rw [← hmb, ow_normDensity_mul_coprime D hm_sq hb_sq hmP hbP hcop_mb]
  have hm_dens_ne : normDensity D m ≠ 0 := (ow_normDensity_pos D hm_sq hmP).ne'
  have h_ratio :
      normDensity D (Nat.lcm d₁ d₂) =
        normDensity D d₁ * normDensity D d₂ * (normDensity D m)⁻¹ := by
    rw [h_lcm_dens, hd₁_dens, hd₂_dens]
    field_simp [hm_dens_ne]
  rw [h_ratio, ow_inv_normDensity_eq_sum_recipExcess D hm_sq hmP]
  have hdiv_eq : m.divisors = (selbergSupport P z).filter (fun r ↦ r ∣ d₁ ∧ r ∣ d₂) := by
    ext r
    constructor
    · intro hr
      rcases Nat.mem_divisors.mp hr with ⟨hrm, _⟩
      rcases Nat.dvd_gcd_iff.mp hrm with ⟨hr₁, hr₂⟩
      exact Finset.mem_filter.mpr ⟨ow_selbergSupport_dvd_closed hd₁ hr₁, hr₁, hr₂⟩
    · intro hr
      rcases Finset.mem_filter.mp hr with ⟨_, hr₁, hr₂⟩
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hr₁ hr₂, hm_pos.ne'⟩
  rw [hdiv_eq]

private lemma ow_sum_moebius_interval {P : ℕ} {z : ℝ} {lo hi : ℕ}
    (hlo : lo ∈ selbergSupport P z) (hhi : hi ∈ selbergSupport P z) :
    (∑ mid ∈ (selbergSupport P z).filter (fun mid ↦ lo ∣ mid ∧ mid ∣ hi),
      (ArithmeticFunction.moebius lo : ℝ) * (ArithmeticFunction.moebius mid : ℝ)) =
      if lo = hi then 1 else 0 := by
  rcases mem_selbergSupport_iff.mp hlo with ⟨⟨hlo_ge, _⟩, hlo_sq, _⟩
  rcases mem_selbergSupport_iff.mp hhi with ⟨⟨hhi_ge, _⟩, hhi_sq, _⟩
  have hlo_pos : 0 < lo := Nat.lt_of_lt_of_le Nat.zero_lt_one hlo_ge
  have hhi_pos : 0 < hi := Nat.lt_of_lt_of_le Nat.zero_lt_one hhi_ge
  by_cases h_dvd : lo ∣ hi
  · set q : ℕ := hi / lo
    have hloq : lo * q = hi := Nat.mul_div_cancel' h_dvd
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hloq
      exact hhi_pos.ne hloq
    have hcop : Nat.Coprime lo q := (Nat.squarefree_mul_iff.mp (hloq.symm ▸ hhi_sq)).1
    have hbij :
        (∑ mid ∈ (selbergSupport P z).filter (fun mid ↦ lo ∣ mid ∧ mid ∣ hi),
          (ArithmeticFunction.moebius lo : ℝ) * (ArithmeticFunction.moebius mid : ℝ)) =
          ∑ k ∈ q.divisors, (ArithmeticFunction.moebius k : ℝ) := by
      symm
      refine Finset.sum_bij (fun k _ ↦ lo * k) ?_ ?_ ?_ ?_
      · intro k hk
        have hlok_hi : lo * k ∣ hi := hloq ▸ mul_dvd_mul_left lo (Nat.dvd_of_mem_divisors hk)
        exact Finset.mem_filter.mpr
          ⟨ow_selbergSupport_dvd_closed hhi hlok_hi, dvd_mul_right lo k, hlok_hi⟩
      · intro k₁ _ k₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hlo_pos heq
      · intro mid hmid
        rcases Finset.mem_filter.mp hmid with ⟨_, hlo_mid, hmid_hi⟩
        refine ⟨mid / lo, ?_, Nat.mul_div_cancel' hlo_mid⟩
        have hmul_dvd : lo * (mid / lo) ∣ lo * q := by
          rw [Nat.mul_div_cancel' hlo_mid, hloq]
          exact hmid_hi
        exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hlo_pos).mp hmul_dvd, hq_ne⟩
      · intro k hk
        have hcop_k : Nat.Coprime lo k := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hk)
        have hmu_mul :
            ArithmeticFunction.moebius (lo * k) =
              ArithmeticFunction.moebius lo * ArithmeticFunction.moebius k :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_k
        have hmu_sq_real : ((ArithmeticFunction.moebius lo : ℝ)) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hlo_sq
        rw [hmu_mul, Int.cast_mul]
        calc (ArithmeticFunction.moebius k : ℝ)
            = ((ArithmeticFunction.moebius lo : ℝ) ^ 2) * (ArithmeticFunction.moebius k : ℝ) := by
              rw [hmu_sq_real, one_mul]
          _ = (ArithmeticFunction.moebius lo : ℝ) *
              ((ArithmeticFunction.moebius lo : ℝ) * (ArithmeticFunction.moebius k : ℝ)) := by
              ring
    rw [hbij]
    have hzeta :
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.zeta) q =
          (1 : ArithmeticFunction ℝ) q := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hzeta
    have hmu_sum : (∑ k ∈ q.divisors, (ArithmeticFunction.moebius k : ℝ)) =
        if q = 1 then 1 else 0 := by
      simpa using hzeta
    rw [hmu_sum]
    have hq_iff : (q = 1) ↔ (lo = hi) := by
      constructor
      · intro hq1
        rw [← hloq, hq1, mul_one]
      · intro heq
        apply Nat.eq_of_mul_eq_mul_left hlo_pos
        rw [hloq, mul_one, heq]
    by_cases hq1 : q = 1
    · rw [ite_eq_left hq1, ite_eq_left (hq_iff.mp hq1)]
    · rw [ite_eq_right hq1, ite_eq_right (mt hq_iff.mpr hq1)]
  · have hne : lo ≠ hi := fun heq ↦ h_dvd (heq ▸ dvd_rfl)
    have hempty : (selbergSupport P z).filter (fun mid ↦ lo ∣ mid ∧ mid ∣ hi) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro mid _ ⟨h1, h2⟩
      exact h_dvd (dvd_trans h1 h2)
    rw [hempty, Finset.sum_empty, ite_eq_right hne]

private lemma ow_mobius_upper_inversion {P : ℕ} {z : ℝ} (w : ℕ → ℝ) {a : ℕ}
    (ha : a ∈ selbergSupport P z) :
    (∑ b ∈ (selbergSupport P z).filter (fun b ↦ a ∣ b),
      (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) *
        ∑ c ∈ (selbergSupport P z).filter (fun c ↦ b ∣ c), w c) = w a := by
  have hexp :
      (∑ b ∈ (selbergSupport P z).filter (fun b ↦ a ∣ b),
        (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) *
          ∑ c ∈ (selbergSupport P z).filter (fun c ↦ b ∣ c), w c) =
        ∑ b ∈ selbergSupport P z, ∑ c ∈ selbergSupport P z,
          if a ∣ b ∧ b ∣ c then
            ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ)) * w c
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a ∣ b
    · rw [ite_eq_left hab, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hbc : b ∣ c
      · rw [ite_eq_left hbc, ite_eq_left ⟨hab, hbc⟩]
      · rw [ite_eq_right hbc, ite_eq_right (fun h ↦ hbc h.2), mul_zero]
    · rw [ite_eq_right hab]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      exact ite_eq_right (fun h ↦ hab h.1)
  rw [hexp, Finset.sum_comm]
  have hc_eval :
      ∀ c ∈ selbergSupport P z,
        (∑ b ∈ selbergSupport P z,
          if a ∣ b ∧ b ∣ c then
            ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ)) * w c
          else 0) = if a = c then w c else 0 := by
    intro c hc
    have hfac :
        (∑ b ∈ selbergSupport P z,
          if a ∣ b ∧ b ∣ c then
            ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ)) * w c
          else 0) =
          (∑ b ∈ (selbergSupport P z).filter (fun b ↦ a ∣ b ∧ b ∣ c),
            (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ)) * w c := by
      rw [Finset.sum_mul, Finset.sum_filter]
    rw [hfac, ow_sum_moebius_interval ha hc]
    split_ifs
    · ring
    · ring
  rw [Finset.sum_congr rfl hc_eval, Finset.sum_ite_eq, ite_eq_left ha]

private lemma ow_lam_mul_normDensity_eq_from_coord
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) {d : ℕ}
    (hd : d ∈ selbergSupport P z) :
    lam d * normDensity D d =
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
          selbergMobiusCoord P D z lam r / recipExcess D r := by
  rw [Finset.mul_sum]
  have hcongr :
      ∀ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
        (ArithmeticFunction.moebius d : ℝ) *
            (selbergMobiusCoord P D z lam r / recipExcess D r) =
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
            ∑ m ∈ (selbergSupport P z).filter (fun m ↦ r ∣ m), lam m * normDensity D m := by
    intro r hr
    have hr_mem := mem_selbergSupport_iff.mp (Finset.mem_filter.mp hr).1
    have hr_pos : 0 < recipExcess D r := ow_recipExcess_pos D hr_mem.2.1 hr_mem.2.2
    rw [ow_selbergMobiusCoord_def]
    field_simp [hr_pos.ne']
  rw [Finset.sum_congr rfl hcongr]
  exact (ow_mobius_upper_inversion (fun m ↦ lam m * normDensity D m) hd).symm

private lemma ow_sum_mobiusCoord_div_recipExcess
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) (lam : ℕ → ℝ) :
    (∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r) = lam 1 := by
  have h1 : 1 ∈ selbergSupport P z := one_mem_selbergSupport P hz
  have hid := ow_lam_mul_normDensity_eq_from_coord P D z lam h1
  have hfilt : (selbergSupport P z).filter (fun r ↦ 1 ∣ r) = selbergSupport P z :=
    Finset.filter_true_of_mem fun r _ ↦ one_dvd r
  rw [normDensity_one, mul_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
    hfilt] at hid
  exact hid.symm

/-! ### 1. Bilinear Polarization and Exact Möbius Diagonalization -/

/-- Symmetric bilinear form associated with `selbergQuadForm`:
`B(λ, ν) = ∑_{d₁, d₂ ∈ selbergSupport P z} λ_{d₁} ν_{d₂} g([d₁, d₂]) / g(1)`. -/
@[expose]
def selbergBilinearForm (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam nu : ℕ → ℝ) : ℝ :=
  ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
    lam d₁ * nu d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1)

/-- Diagonal evaluation `selbergBilinearForm P D z lam lam = selbergQuadForm P D z lam`. -/
@[scoped simp]
theorem selbergBilinearForm_self (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergBilinearForm P D z lam lam = selbergQuadForm P D z lam :=
  rfl

/-- Symmetry `selbergBilinearForm P D z lam nu = selbergBilinearForm P D z nu lam`. -/
theorem selbergBilinearForm_comm (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam nu : ℕ → ℝ) :
    selbergBilinearForm P D z lam nu = selbergBilinearForm P D z nu lam := by
  unfold selbergBilinearForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Nat.lcm_comm]
  ring

/-- Vanishing of `selbergBilinearForm` at `lam = 0`. -/
@[scoped simp]
theorem selbergBilinearForm_zero_left (P : ℕ) (D : SelbergDensity P) (z : ℝ) (nu : ℕ → ℝ) :
    selbergBilinearForm P D z 0 nu = 0 := by
  simp [selbergBilinearForm]

/-- Vanishing of `selbergBilinearForm` at `nu = 0`. -/
@[scoped simp]
theorem selbergBilinearForm_zero_right (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergBilinearForm P D z lam 0 = 0 := by
  simp [selbergBilinearForm]

/-- Exact Möbius diagonalization of the Selberg bilinear form:
`B(λ, ν) = ∑_{r ∈ selbergSupport P z} y_r(λ) y_r(ν) / h(r)`
(Friedlander–Iwaniec, *Opera de Cribro*, §7.1). -/
theorem selbergBilinearForm_eq_sum_mobiusCoord
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam nu : ℕ → ℝ) :
    selbergBilinearForm P D z lam nu =
      ∑ r ∈ selbergSupport P z,
        selbergMobiusCoord P D z lam r * selbergMobiusCoord P D z nu r / recipExcess D r := by
  unfold selbergBilinearForm
  have hstep1 :
      (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * nu d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1)) =
        ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          ∑ r ∈ selbergSupport P z,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (lam d₁ * normDensity D d₁) * (nu d₂ * normDensity D d₂) * recipExcess D r
            else 0 := by
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hfilt :
        (∑ r ∈ (selbergSupport P z).filter (fun r ↦ r ∣ d₁ ∧ r ∣ d₂), recipExcess D r) =
          ∑ r ∈ selbergSupport P z, if r ∣ d₁ ∧ r ∣ d₂ then recipExcess D r else (0 : ℝ) := by
      rw [Finset.sum_filter]
    rw [ow_lcm_normDensity_eq D hd₁ hd₂, hfilt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · ring
    · ring
  rw [hstep1]
  have hswap1 :
      (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        ∑ r ∈ selbergSupport P z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (lam d₁ * normDensity D d₁) * (nu d₂ * normDensity D d₂) * recipExcess D r
          else 0) =
        ∑ r ∈ selbergSupport P z, ∑ d₁ ∈ selbergSupport P z,
          ∑ d₂ ∈ selbergSupport P z,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (lam d₁ * normDensity D d₁) * (nu d₂ * normDensity D d₂) * recipExcess D r
            else 0 := by
    trans (∑ d₁ ∈ selbergSupport P z, ∑ r ∈ selbergSupport P z,
        ∑ d₂ ∈ selbergSupport P z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (lam d₁ * normDensity D d₁) * (nu d₂ * normDensity D d₂) * recipExcess D r
          else 0)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rcases mem_selbergSupport_iff.mp hr with ⟨_, hr_sq, hrP⟩
  have hr_pos : 0 < recipExcess D r := ow_recipExcess_pos D hr_sq hrP
  have hmu_sq_real : ((ArithmeticFunction.moebius r : ℝ)) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr_sq
  have hS₁ :
      recipExcess D r *
          (∑ d₁ ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d₁ * normDensity D d₁) =
        ∑ d₁ ∈ selbergSupport P z,
          recipExcess D r * (if r ∣ d₁ then lam d₁ * normDensity D d₁ else (0 : ℝ)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
  have hS₂ :
      (∑ d₂ ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), nu d₂ * normDensity D d₂) =
        ∑ d₂ ∈ selbergSupport P z, if r ∣ d₂ then nu d₂ * normDensity D d₂ else (0 : ℝ) := by
    rw [Finset.sum_filter]
  have hprod_sum :
      (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        if r ∣ d₁ ∧ r ∣ d₂ then
          (lam d₁ * normDensity D d₁) * (nu d₂ * normDensity D d₂) * recipExcess D r
        else 0) =
        recipExcess D r *
          (∑ d₁ ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d₁ * normDensity D d₁) *
          (∑ d₂ ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), nu d₂ * normDensity D d₂) := by
    rw [hS₁, hS₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    by_cases hr₁ : r ∣ d₁
    · by_cases hr₂ : r ∣ d₂
      · rw [ite_eq_left ⟨hr₁, hr₂⟩, ite_eq_left hr₁, ite_eq_left hr₂]
        ring
      · rw [ite_eq_right (fun h ↦ hr₂ h.2), ite_eq_right hr₂, mul_zero]
    · rw [ite_eq_right (fun h ↦ hr₁ h.1), ite_eq_right hr₁, mul_zero, zero_mul]
  rw [hprod_sum, ow_selbergMobiusCoord_def, ow_selbergMobiusCoord_def]
  set S₁ : ℝ := ∑ d₁ ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d₁ * normDensity D d₁
  set S₂ : ℝ := ∑ d₂ ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), nu d₂ * normDensity D d₂
  have hcalc :
      ((ArithmeticFunction.moebius r : ℝ) * recipExcess D r * S₁) *
          ((ArithmeticFunction.moebius r : ℝ) * recipExcess D r * S₂) / recipExcess D r =
        (((ArithmeticFunction.moebius r : ℝ)) ^ 2) * recipExcess D r * S₁ * S₂ := by
    field_simp [hr_pos.ne']
  rw [hcalc, hmu_sq_real, one_mul]

/-- Bilinear polarization identity `Q(λ + ν) = Q(λ) + 2 B(λ, ν) + Q(ν)`. -/
theorem selbergQuadForm_polarization
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam nu : ℕ → ℝ) :
    selbergQuadForm P D z (fun d ↦ lam d + nu d) =
      selbergQuadForm P D z lam + 2 * selbergBilinearForm P D z lam nu +
        selbergQuadForm P D z nu := by
  have hb_add :
      selbergQuadForm P D z (fun d ↦ lam d + nu d) =
        selbergQuadForm P D z lam + selbergBilinearForm P D z lam nu +
          selbergBilinearForm P D z nu lam + selbergQuadForm P D z nu := by
    rw [ow_selbergQuadForm_def, ow_selbergQuadForm_def, ow_selbergQuadForm_def]
    unfold selbergBilinearForm
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    ring
  rw [hb_add, selbergBilinearForm_comm P D z nu lam]
  ring

/-- Selberg's exact quadratic diagonalization identity:
`selbergQuadForm P D z lam = ∑_{r ∈ selbergSupport P z} (selbergMobiusCoord P D z lam r)^2 / h(r)`
(Friedlander–Iwaniec, *Opera de Cribro*, Theorem 7.1, Eq. (7.8)). -/
theorem selbergQuadForm_eq_sum_mobiusCoord_sq
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P D z lam =
      ∑ r ∈ selbergSupport P z, (selbergMobiusCoord P D z lam r) ^ 2 / recipExcess D r := by
  rw [← selbergBilinearForm_self, selbergBilinearForm_eq_sum_mobiusCoord]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sq]

/-- Vanishing of `selbergQuadForm` at the identically zero weight `lam = 0`. -/
@[scoped simp]
theorem selbergQuadForm_zero (P : ℕ) (D : SelbergDensity P) (z : ℝ) :
    selbergQuadForm P D z 0 = 0 := by
  rw [← selbergBilinearForm_self, selbergBilinearForm_zero_left]

/-- Quadratic homogeneity `Q(c • λ) = c^2 Q(λ)`. -/
theorem selbergQuadForm_smul
    (P : ℕ) (D : SelbergDensity P) (z c : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P D z (fun d ↦ c * lam d) = c ^ 2 * selbergQuadForm P D z lam := by
  rw [ow_selbergQuadForm_def, ow_selbergQuadForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  ring

/-- `selbergQuadForm P D z` depends only on the values of `lam` on `selbergSupport P z`. -/
theorem selbergQuadForm_congr_on_support {P : ℕ} {D : SelbergDensity P} {z : ℝ}
    {lam₁ lam₂ : ℕ → ℝ} (h : ∀ d ∈ selbergSupport P z, lam₁ d = lam₂ d) :
    selbergQuadForm P D z lam₁ = selbergQuadForm P D z lam₂ := by
  rw [ow_selbergQuadForm_def, ow_selbergQuadForm_def]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  rw [h d₁ hd₁, h d₂ hd₂]

/-- Global positive semidefiniteness `0 ≤ selbergQuadForm P D z lam` for every `lam : ℕ → ℝ`. -/
theorem selbergQuadForm_nonneg
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    0 ≤ selbergQuadForm P D z lam := by
  rw [selbergQuadForm_eq_sum_mobiusCoord_sq]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  rw [mem_selbergSupport_iff] at hr
  exact div_nonneg (sq_nonneg _) (ow_recipExcess_pos D hr.2.1 hr.2.2).le

/-- Strict positive definiteness on `selbergSupport P z`: `selbergQuadForm P D z lam = 0` if and
only if `lam` vanishes at every `d ∈ selbergSupport P z`. -/
theorem selbergQuadForm_eq_zero_iff
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P D z lam = 0 ↔ ∀ d ∈ selbergSupport P z, lam d = 0 := by
  constructor
  · intro hzero d hd
    rw [selbergQuadForm_eq_sum_mobiusCoord_sq] at hzero
    have hnonneg :
        ∀ r ∈ selbergSupport P z,
          0 ≤ (selbergMobiusCoord P D z lam r) ^ 2 / recipExcess D r := by
      intro r hr
      rw [mem_selbergSupport_iff] at hr
      exact div_nonneg (sq_nonneg _) (ow_recipExcess_pos D hr.2.1 hr.2.2).le
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    have hy_zero : ∀ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r = 0 := by
      intro r hr
      have hr_mem := mem_selbergSupport_iff.mp hr
      have hr_pos : 0 < recipExcess D r := ow_recipExcess_pos D hr_mem.2.1 hr_mem.2.2
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (hterm_zero r hr)).resolve_right hr_pos.ne')
    have hrec := ow_lam_mul_normDensity_eq_from_coord P D z lam hd
    have hsum_zero :
        (∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
          selbergMobiusCoord P D z lam r / recipExcess D r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [hy_zero r (Finset.mem_filter.mp hr).1, zero_div]
    rw [hsum_zero, mul_zero] at hrec
    have hd_mem := mem_selbergSupport_iff.mp hd
    exact (mul_eq_zero.mp hrec).resolve_right (ow_normDensity_pos D hd_mem.2.1 hd_mem.2.2).ne'
  · intro hvan
    rw [selbergQuadForm_congr_on_support (lam₂ := 0) hvan, selbergQuadForm_zero]

/-! ### 2. Completion of Squares and Global Lower Bound -/

/-- Nonnegative quadratic excess measuring the `h⁻¹`-weighted `ℓ²` deviation of the Möbius
coordinates `selbergMobiusCoord P D z lam` from the optimal constant value
`(selbergSumG P D z)⁻¹`:
`E(λ) = ∑_{r ∈ selbergSupport P z} (y_r(λ) - G(P, D, z)⁻¹)^2 / h(r)`. -/
@[expose]
def selbergQuadExcess (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) : ℝ :=
  ∑ r ∈ selbergSupport P z,
    (selbergMobiusCoord P D z lam r - (selbergSumG P D z)⁻¹) ^ 2 / recipExcess D r

/-- Nonnegativity `0 ≤ selbergQuadExcess P D z lam` for all weights `lam : ℕ → ℝ`. -/
theorem selbergQuadExcess_nonneg
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    0 ≤ selbergQuadExcess P D z lam := by
  unfold selbergQuadExcess
  refine Finset.sum_nonneg fun r hr ↦ ?_
  rw [mem_selbergSupport_iff] at hr
  exact div_nonneg (sq_nonneg _) (ow_recipExcess_pos D hr.2.1 hr.2.2).le

/-- Vanishing characterization of `selbergQuadExcess`: the excess vanishes if and only if every
Möbius coordinate on `selbergSupport P z` equals `(selbergSumG P D z)⁻¹`. -/
theorem selbergQuadExcess_eq_zero_iff
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadExcess P D z lam = 0 ↔
      ∀ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r = (selbergSumG P D z)⁻¹ := by
  unfold selbergQuadExcess
  have hnonneg :
      ∀ r ∈ selbergSupport P z,
        0 ≤ (selbergMobiusCoord P D z lam r - (selbergSumG P D z)⁻¹) ^ 2 / recipExcess D r := by
    intro r hr
    rw [mem_selbergSupport_iff] at hr
    exact div_nonneg (sq_nonneg _) (ow_recipExcess_pos D hr.2.1 hr.2.2).le
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine forall₂_congr fun r hr ↦ ?_
  have hr_mem := mem_selbergSupport_iff.mp hr
  have hr_pos : 0 < recipExcess D r := ow_recipExcess_pos D hr_mem.2.1 hr_mem.2.2
  rw [div_eq_zero_iff]
  constructor
  · intro h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h.resolve_right hr_pos.ne'))
  · intro heq
    left
    rw [heq, sub_self, sq, zero_mul]

/-- Exact completion-of-squares identity for the Selberg quadratic form under the sieve
normalization `1 ≤ z` and `lam 1 = 1`:
`selbergQuadForm P D z lam = (selbergSumG P D z)⁻¹ + selbergQuadExcess P D z lam`
(Friedlander–Iwaniec, *Opera de Cribro*, Theorem 7.1, Eq. (7.9)). -/
theorem selbergQuadForm_eq_inv_sumG_add_sq
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ} (hlam : lam 1 = 1) :
    selbergQuadForm P D z lam = (selbergSumG P D z)⁻¹ + selbergQuadExcess P D z lam := by
  have hG_ne : selbergSumG P D z ≠ 0 := (ow_selbergSumG_pos P D hz).ne'
  have hlin :
      (∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r) = 1 := by
    rw [ow_sum_mobiusCoord_div_recipExcess P D hz lam, hlam]
  unfold selbergQuadExcess
  rw [selbergQuadForm_eq_sum_mobiusCoord_sq]
  have hexpand :
      (∑ r ∈ selbergSupport P z,
        (selbergMobiusCoord P D z lam r - (selbergSumG P D z)⁻¹) ^ 2 / recipExcess D r) =
        (∑ r ∈ selbergSupport P z, (selbergMobiusCoord P D z lam r) ^ 2 / recipExcess D r) -
          2 * (selbergSumG P D z)⁻¹ *
            (∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r) +
          ((selbergSumG P D z)⁻¹) ^ 2 * selbergSumG P D z := by
    rw [ow_selbergSumG_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hG_cancel : ((selbergSumG P D z)⁻¹) ^ 2 * selbergSumG P D z = (selbergSumG P D z)⁻¹ := by
    field_simp [hG_ne]
  rw [hexpand, hlin, hG_cancel]
  ring

/-- Global Selberg lower bound: for `1 ≤ z` and every sieve weight `lam : ℕ → ℝ` normalized by
`lam 1 = 1`, `(selbergSumG P D z)⁻¹ ≤ selbergQuadForm P D z lam`. -/
theorem inv_selbergSumG_le_selbergQuadForm
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ} (hlam : lam 1 = 1) :
    (selbergSumG P D z)⁻¹ ≤ selbergQuadForm P D z lam := by
  rw [selbergQuadForm_eq_inv_sumG_add_sq P D hz hlam]
  linarith [selbergQuadExcess_nonneg P D z lam]

/-! ### 3. Optimal Selberg Weights: Attainment and Global Uniqueness -/

/-- Support condition: `selbergOptWeight P D z d = 0` outside `selbergSupport P z`. -/
theorem selbergOptWeight_support
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) {d : ℕ} (hd : d ∉ selbergSupport P z) :
    selbergOptWeight P D z d = 0 := by
  rw [ow_selbergOptWeight_def, ite_eq_right hd]

/-- Normalization `selbergOptWeight P D z 1 = 1` whenever `1 ≤ z`. -/
@[scoped simp]
theorem selbergOptWeight_one
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    selbergOptWeight P D z 1 = 1 := by
  have h1 : 1 ∈ selbergSupport P z := one_mem_selbergSupport P hz
  have hG_ne : selbergSumG P D z ≠ 0 := (ow_selbergSumG_pos P D hz).ne'
  have hfilt : (selbergSupport P z).filter (fun r ↦ 1 ∣ r) = selbergSupport P z :=
    Finset.filter_true_of_mem fun r _ ↦ one_dvd r
  rw [ow_selbergOptWeight_def, ite_eq_left h1, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    normDensity_one, one_mul, hfilt, ← ow_selbergSumG_def]
  exact div_mul_cancel₀ 1 hG_ne

/-- Constant Möbius coordinates of `selbergOptWeight`: for `1 ≤ z` and every
`r ∈ selbergSupport P z`,
`selbergMobiusCoord P D z (selbergOptWeight P D z) r = (selbergSumG P D z)⁻¹`. -/
theorem selbergMobiusCoord_selbergOptWeight
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {r : ℕ} (hr : r ∈ selbergSupport P z) :
    selbergMobiusCoord P D z (selbergOptWeight P D z) r = (selbergSumG P D z)⁻¹ := by
  have hr_mem := mem_selbergSupport_iff.mp hr
  have hr_pos : 0 < recipExcess D r := ow_recipExcess_pos D hr_mem.2.1 hr_mem.2.2
  have hG_ne : selbergSumG P D z ≠ 0 := (ow_selbergSumG_pos P D hz).ne'
  rw [ow_selbergMobiusCoord_def]
  have hpull :
      (ArithmeticFunction.moebius r : ℝ) * recipExcess D r *
          (∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d),
            selbergOptWeight P D z d * normDensity D d) =
        recipExcess D r * (selbergSumG P D z)⁻¹ *
          ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d),
            (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius d : ℝ) *
              ∑ s ∈ (selbergSupport P z).filter (fun s ↦ d ∣ s), (recipExcess D s)⁻¹ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_supp : d ∈ selbergSupport P z := (Finset.mem_filter.mp hd).1
    have hd_mem := mem_selbergSupport_iff.mp hd_supp
    have hd_dens_ne : normDensity D d ≠ 0 := (ow_normDensity_pos D hd_mem.2.1 hd_mem.2.2).ne'
    rw [ow_selbergOptWeight_def, ite_eq_left hd_supp]
    field_simp [hd_dens_ne, hG_ne]
  rw [hpull, ow_mobius_upper_inversion (fun s ↦ (recipExcess D s)⁻¹) hr]
  field_simp [hr_pos.ne']

/-- Vanishing of `selbergQuadExcess` at `selbergOptWeight P D z` for `1 ≤ z`. -/
@[scoped simp]
theorem selbergQuadExcess_selbergOptWeight
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    selbergQuadExcess P D z (selbergOptWeight P D z) = 0 := by
  rw [selbergQuadExcess_eq_zero_iff]
  intro r hr
  exact selbergMobiusCoord_selbergOptWeight P D hz hr

/-- Exact optimal value of the Selberg quadratic form: for `1 ≤ z`,
`selbergQuadForm P D z (selbergOptWeight P D z) = (selbergSumG P D z)⁻¹`
(Friedlander–Iwaniec, *Opera de Cribro*, Theorem 7.1). -/
theorem selbergQuadForm_selbergOptWeight
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    selbergQuadForm P D z (selbergOptWeight P D z) = (selbergSumG P D z)⁻¹ := by
  rw [selbergQuadForm_eq_inv_sumG_add_sq P D hz (selbergOptWeight_one P D hz),
    selbergQuadExcess_selbergOptWeight P D hz, add_zero]

/-- Euler–Lagrange bilinear identity: pairing any weight `lam : ℕ → ℝ` against `selbergOptWeight`
yields `B(λ, λ^{opt}) = λ_1 * (selbergSumG P D z)⁻¹`. -/
theorem selbergBilinearForm_selbergOptWeight_right
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) (lam : ℕ → ℝ) :
    selbergBilinearForm P D z lam (selbergOptWeight P D z) =
      lam 1 * (selbergSumG P D z)⁻¹ := by
  rw [selbergBilinearForm_eq_sum_mobiusCoord]
  have hcongr :
      (∑ r ∈ selbergSupport P z,
        selbergMobiusCoord P D z lam r *
          selbergMobiusCoord P D z (selbergOptWeight P D z) r / recipExcess D r) =
        (selbergSumG P D z)⁻¹ *
          ∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [selbergMobiusCoord_selbergOptWeight P D hz hr]
    ring
  rw [hcongr, ow_sum_mobiusCoord_div_recipExcess P D hz lam, mul_comm]

/-- Unique global minimizer theorem for the Selberg $\Lambda^2$ sieve: for `1 ≤ z` and any weight
`lam : ℕ → ℝ` normalized by `lam 1 = 1`, `selbergQuadForm P D z lam = (selbergSumG P D z)⁻¹` holds
if and only if `lam` agrees pointwise with `selbergOptWeight P D z` on `selbergSupport P z`
(Friedlander–Iwaniec, *Opera de Cribro*, Theorem 7.1). -/
theorem selbergQuadForm_eq_inv_sumG_iff_eq_optWeight
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ} (hlam : lam 1 = 1) :
    selbergQuadForm P D z lam = (selbergSumG P D z)⁻¹ ↔
      ∀ d ∈ selbergSupport P z, lam d = selbergOptWeight P D z d := by
  constructor
  · intro hmin d hd
    have hdecomp := selbergQuadForm_eq_inv_sumG_add_sq P D hz hlam
    have hexcess_zero : selbergQuadExcess P D z lam = 0 := by linarith
    have hy_const := (selbergQuadExcess_eq_zero_iff P D z lam).mp hexcess_zero
    have hrec := ow_lam_mul_normDensity_eq_from_coord P D z lam hd
    have hd_mem := mem_selbergSupport_iff.mp hd
    have hd_dens_ne : normDensity D d ≠ 0 := (ow_normDensity_pos D hd_mem.2.1 hd_mem.2.2).ne'
    have hG_ne : selbergSumG P D z ≠ 0 := (ow_selbergSumG_pos P D hz).ne'
    have hsum_eq :
        (∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
          selbergMobiusCoord P D z lam r / recipExcess D r) =
          (selbergSumG P D z)⁻¹ *
            ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hy_const r (Finset.mem_filter.mp hr).1, div_eq_mul_inv]
    rw [hsum_eq] at hrec
    rw [ow_selbergOptWeight_def, ite_eq_left hd]
    apply mul_right_cancel₀ hd_dens_ne
    rw [hrec]
    field_simp [hd_dens_ne, hG_ne]
  · intro heq
    rw [selbergQuadForm_congr_on_support heq]
    exact selbergQuadForm_selbergOptWeight P D hz

/-! ### 4. Classical Base Cases (`1 ≤ z < 2` and `P = 6, z = 6`) and Hypothesis Sharpness -/

/-- Evaluation of `selbergQuadForm` on the trivial delta weight `d ↦ if d = 1 then 1 else 0` when
`1 ≤ z`. -/
theorem selbergQuadForm_ite_one
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    selbergQuadForm P D z (fun d ↦ if d = 1 then 1 else 0) = 1 := by
  have h1 : 1 ∈ selbergSupport P z := one_mem_selbergSupport P hz
  have hg1_ne : D.g 1 ≠ 0 := D.g_one_pos.ne'
  rw [ow_selbergQuadForm_def]
  have houter :
      ∀ d₁ ∈ selbergSupport P z,
        (∑ d₂ ∈ selbergSupport P z,
          (if d₁ = 1 then (1 : ℝ) else 0) * (if d₂ = 1 then 1 else 0) *
            (D.g (Nat.lcm d₁ d₂) / D.g 1)) =
          if d₁ = 1 then 1 else 0 := by
    intro d₁ _
    by_cases hd₁ : d₁ = 1
    · subst hd₁
      rw [ite_eq_left rfl]
      have hinner :
          ∀ d₂ ∈ selbergSupport P z,
            (1 : ℝ) * (if d₂ = 1 then 1 else 0) * (D.g (Nat.lcm 1 d₂) / D.g 1) =
              if d₂ = 1 then 1 else 0 := by
        intro d₂ _
        by_cases hd₂ : d₂ = 1
        · subst hd₂
          simp [hg1_ne]
        · simp [hd₂]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left h1]
    · simp [hd₁]
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq', ite_eq_left h1]

/-- Evaluation of `selbergBilinearForm` against the trivial delta weight
`d ↦ if d = 1 then 1 else 0` on the left when `1 ≤ z`. -/
theorem selbergBilinearForm_ite_one_left
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) (nu : ℕ → ℝ) :
    selbergBilinearForm P D z (fun d ↦ if d = 1 then 1 else 0) nu =
      ∑ d ∈ selbergSupport P z, nu d * normDensity D d := by
  have h1 : 1 ∈ selbergSupport P z := one_mem_selbergSupport P hz
  unfold selbergBilinearForm
  have houter :
      ∀ d₁ ∈ selbergSupport P z,
        (∑ d₂ ∈ selbergSupport P z,
          (if d₁ = 1 then (1 : ℝ) else 0) * nu d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1)) =
          if d₁ = 1 then ∑ d ∈ selbergSupport P z, nu d * normDensity D d else 0 := by
    intro d₁ _
    by_cases hd₁ : d₁ = 1
    · subst hd₁
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      rw [one_mul, Nat.lcm_one_left, ← ow_normDensity_def]
    · simp [hd₁]
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq', ite_eq_left h1]

/-- Degenerate trivial-sieve regime `1 ≤ z < 2`: the support collapses to `{1}`, the optimal Selberg
weight reduces to the Kronecker delta at `1`, and the minimum quadratic value equals `1`. -/
theorem selbergOptWeight_of_lt_two
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2) :
    selbergSupport P z = {1} ∧
      (∀ d : ℕ, selbergOptWeight P D z d = if d = 1 then 1 else 0) ∧
      selbergQuadForm P D z (selbergOptWeight P D z) = 1 := by
  have hfloor : ⌊z⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ z)]
    exact ⟨by norm_num [hz1], by norm_num [hz2]⟩
  have hsupp : selbergSupport P z = {1} := by
    ext d
    rw [mem_selbergSupport_iff, hfloor, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd1, hdz⟩, _, _⟩
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, one_dvd P⟩
  refine ⟨hsupp, ?_, ?_⟩
  · intro d
    by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl, selbergOptWeight_one P D hz1]
    · rw [ite_eq_right hd1]
      apply selbergOptWeight_support
      rw [hsupp, Finset.mem_singleton]
      exact hd1
  · rw [selbergQuadForm_selbergOptWeight P D hz1, ow_selbergSumG_def, hsupp,
      Finset.sum_singleton, recipExcess_one, inv_one, inv_one]

private lemma ow_selbergSupport_six :
    selbergSupport 6 (6 : ℝ) = ({1, 2, 3, 6} : Finset ℕ) := by
  have hfloor : ⌊(6 : ℝ)⌋₊ = 6 := by norm_num
  have hsq6 : Squarefree 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  ext d
  rw [mem_selbergSupport_iff, hfloor]
  constructor
  · rintro ⟨⟨hd1, hd6⟩, _, hd_dvd⟩
    interval_cases d
    · simp
    · simp
    · simp
    · omega
    · omega
    · simp
  · intro hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨⟨by decide, by decide⟩, squarefree_one, by decide⟩
    · exact ⟨⟨by decide, by decide⟩, Nat.prime_two.squarefree, by decide⟩
    · exact ⟨⟨by decide, by decide⟩, Nat.prime_three.squarefree, by decide⟩
    · exact ⟨⟨by decide, by decide⟩, hsq6, by decide⟩

private lemma ow_recipExcess_six :
    recipExcess (reciprocalSieveDensity 6) 1 = 1 ∧
      recipExcess (reciprocalSieveDensity 6) 2 = 1 ∧
      recipExcess (reciprocalSieveDensity 6) 3 = 2 ∧
      recipExcess (reciprocalSieveDensity 6) 6 = 2 := by
  have h2 : recipExcess (reciprocalSieveDensity 6) 2 = 1 := by
    rw [ow_recipExcess_def, Nat.prime_two.primeFactors, Finset.prod_singleton]
    simp [reciprocalSieveDensity_apply]
    norm_num
  have h3 : recipExcess (reciprocalSieveDensity 6) 3 = 2 := by
    rw [ow_recipExcess_def, Nat.prime_three.primeFactors, Finset.prod_singleton]
    simp [reciprocalSieveDensity_apply]
    norm_num
  have h6 : recipExcess (reciprocalSieveDensity 6) 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl]
    rw [ow_recipExcess_mul_coprime (reciprocalSieveDensity 6) (by decide : Nat.Coprime 2 3)]
    rw [h2, h3]
    norm_num
  exact ⟨recipExcess_one _, h2, h3, h6⟩

private lemma ow_selbergSumG_six :
    selbergSumG 6 (reciprocalSieveDensity 6) 6 = 3 := by
  rcases ow_recipExcess_six with ⟨h1, h2, h3, h6⟩
  rw [ow_selbergSumG_def, ow_selbergSupport_six]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, h6]
  norm_num

/-- Explicit classical evaluation of `selbergOptWeight` for `P = 6`, `z = 6`, and
`reciprocalSieveDensity 6` at all divisors `d ∈ {1, 2, 3, 6}`:
`λ_1^{opt} = 1`, `λ_2^{opt} = -1`, `λ_3^{opt} = -1`, `λ_6^{opt} = 1`. -/
theorem selbergOptWeight_six_reciprocal :
    selbergOptWeight 6 (reciprocalSieveDensity 6) 6 1 = 1 ∧
      selbergOptWeight 6 (reciprocalSieveDensity 6) 6 2 = -1 ∧
      selbergOptWeight 6 (reciprocalSieveDensity 6) 6 3 = -1 ∧
      selbergOptWeight 6 (reciprocalSieveDensity 6) 6 6 = 1 := by
  rcases ow_recipExcess_six with ⟨_, h2, h3, h6⟩
  have h1_val : selbergOptWeight 6 (reciprocalSieveDensity 6) 6 1 = 1 :=
    selbergOptWeight_one 6 (reciprocalSieveDensity 6) (by norm_num : (1 : ℝ) ≤ 6)
  have hnorm : ∀ d : ℕ, normDensity (reciprocalSieveDensity 6) d = (d : ℝ)⁻¹ := by
    intro d
    rw [ow_normDensity_def, reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
    norm_num
  have hmu6 : ArithmeticFunction.moebius 6 = 1 := by
    have hcop23 : Nat.Coprime 2 3 := by decide
    rw [show (6 : ℕ) = 2 * 3 by rfl]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop23]
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num
  have h2_val : selbergOptWeight 6 (reciprocalSieveDensity 6) 6 2 = -1 := by
    have hmem2 : 2 ∈ selbergSupport 6 (6 : ℝ) := by
      rw [ow_selbergSupport_six]
      decide
    have hfilt2 :
        (selbergSupport 6 (6 : ℝ)).filter (fun r ↦ 2 ∣ r) = ({2, 6} : Finset ℕ) := by
      rw [ow_selbergSupport_six]
      decide
    rw [ow_selbergOptWeight_def, ite_eq_left hmem2,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      hnorm 2, ow_selbergSumG_six, hfilt2, Finset.sum_insert (by decide), Finset.sum_singleton,
      h2, h6]
    norm_num
  have h3_val : selbergOptWeight 6 (reciprocalSieveDensity 6) 6 3 = -1 := by
    have hmem3 : 3 ∈ selbergSupport 6 (6 : ℝ) := by
      rw [ow_selbergSupport_six]
      decide
    have hfilt3 :
        (selbergSupport 6 (6 : ℝ)).filter (fun r ↦ 3 ∣ r) = ({3, 6} : Finset ℕ) := by
      rw [ow_selbergSupport_six]
      decide
    rw [ow_selbergOptWeight_def, ite_eq_left hmem3,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three,
      hnorm 3, ow_selbergSumG_six, hfilt3, Finset.sum_insert (by decide), Finset.sum_singleton,
      h3, h6]
    norm_num
  have h6_val : selbergOptWeight 6 (reciprocalSieveDensity 6) 6 6 = 1 := by
    have hmem6 : 6 ∈ selbergSupport 6 (6 : ℝ) := by
      rw [ow_selbergSupport_six]
      decide
    have hfilt6 :
        (selbergSupport 6 (6 : ℝ)).filter (fun r ↦ 6 ∣ r) = ({6} : Finset ℕ) := by
      rw [ow_selbergSupport_six]
      decide
    rw [ow_selbergOptWeight_def, ite_eq_left hmem6, hmu6, hnorm 6, ow_selbergSumG_six, hfilt6,
      Finset.sum_singleton, h6]
    norm_num
  exact ⟨h1_val, h2_val, h3_val, h6_val⟩

/-- Explicit quadratic-form gain at `P = 6, z = 6` for `reciprocalSieveDensity 6`:
`selbergSumG = 3` and `selbergQuadForm (λ^{opt}) = 1 / 3 < 1 = selbergQuadForm (δ_1)`. -/
theorem selbergQuadForm_six_reciprocal :
    selbergSumG 6 (reciprocalSieveDensity 6) 6 = 3 ∧
      selbergQuadForm 6 (reciprocalSieveDensity 6) 6
        (selbergOptWeight 6 (reciprocalSieveDensity 6) 6) = 1 / 3 ∧
      selbergQuadForm 6 (reciprocalSieveDensity 6) 6
        (selbergOptWeight 6 (reciprocalSieveDensity 6) 6) <
        selbergQuadForm 6 (reciprocalSieveDensity 6) 6 (fun d ↦ if d = 1 then 1 else 0) := by
  have hz : (1 : ℝ) ≤ 6 := by norm_num
  have hopt :
      selbergQuadForm 6 (reciprocalSieveDensity 6) 6
        (selbergOptWeight 6 (reciprocalSieveDensity 6) 6) = 1 / 3 := by
    rw [selbergQuadForm_selbergOptWeight 6 (reciprocalSieveDensity 6) hz, ow_selbergSumG_six]
    norm_num
  have htriv :
      selbergQuadForm 6 (reciprocalSieveDensity 6) 6 (fun d ↦ if d = 1 then 1 else 0) = 1 :=
    selbergQuadForm_ite_one 6 (reciprocalSieveDensity 6) hz
  refine ⟨ow_selbergSumG_six, hopt, ?_⟩
  rw [hopt, htriv]
  norm_num

/-- Strict optimality sharpness: any normalized sieve weight `lam` (`lam 1 = 1`) that differs from
`selbergOptWeight P D z` at even a single `d ∈ selbergSupport P z` satisfies the strict inequality
`(selbergSumG P D z)⁻¹ < selbergQuadForm P D z lam`. -/
theorem selbergQuadForm_strict_gt_of_ne_optWeight
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) {lam : ℕ → ℝ} (hlam : lam 1 = 1)
    (hne : ∃ d ∈ selbergSupport P z, lam d ≠ selbergOptWeight P D z d) :
    (selbergSumG P D z)⁻¹ < selbergQuadForm P D z lam := by
  have hle : (selbergSumG P D z)⁻¹ ≤ selbergQuadForm P D z lam :=
    inv_selbergSumG_le_selbergQuadForm P D hz hlam
  have h_not_eq : selbergQuadForm P D z lam ≠ (selbergSumG P D z)⁻¹ := by
    intro heq
    rcases hne with ⟨d, hd, hd_ne⟩
    exact hd_ne ((selbergQuadForm_eq_inv_sumG_iff_eq_optWeight P D hz hlam).mp heq d hd)
  exact lt_of_le_of_ne hle h_not_eq.symm

/-- Normalization-constraint sharpness: dropping the hypothesis `lam 1 = 1` allows the identically
zero weight `lam = 0`, for which `selbergQuadForm P D z 0 = 0 < (selbergSumG P D z)⁻¹` whenever
`1 ≤ z`. -/
theorem selbergQuadForm_zero_lt_inv_sumG_without_norm
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    selbergQuadForm P D z 0 = 0 ∧ selbergQuadForm P D z 0 < (selbergSumG P D z)⁻¹ := by
  have h0 : selbergQuadForm P D z 0 = 0 := selbergQuadForm_zero P D z
  have hpos : 0 < (selbergSumG P D z)⁻¹ := inv_pos.mpr (ow_selbergSumG_pos P D hz)
  exact ⟨h0, h0 ▸ hpos⟩

end PaperLib.NumberTheory.Sieve.ProgressionSieve
