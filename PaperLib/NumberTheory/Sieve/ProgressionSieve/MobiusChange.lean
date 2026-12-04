/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs

import Mathlib.Tactic

/-!
# Selberg's Möbius Change of Variables and Arithmetic Density Identities

This module develops the arithmetic and linear-algebraic foundation of Selberg's Möbius change of
variables for the quadratic $\Lambda^2$ sieve (Friedlander and Iwaniec, *Opera de Cribro*, Ch. 7,
§7.1, Eqs. (7.4)–(7.9), and §7.4; Montgomery and Vaughan 1973, *Mathematika* 20, 119–134):

1. **Divisor-closedness and lattice structure on `selbergSupport P z`**:
   Downward divisibility closure `selbergSupport_dvd_closed`, greatest-common-divisor closure
   `selbergSupport_gcd_mem`, truncation monotonicity `selbergSupport_subset_of_le`, divisor-filter
   reduction `filter_dvd_selbergSupport_eq_divisors`, least-common-multiple squarefreeness
   `squarefree_lcm`, normalized-density multiplicativity `normDensity_mul_coprime`, prime-factor
   product representation `normDensity_eq_prod_primeFactors`, strict positivity `normDensity_pos`,
   prime upper bound `normDensity_lt_one_of_prime`, general upper bound `normDensity_le_one`, and
   the least-common-multiple / greatest-common-divisor factorization `normDensity_lcm_mul_gcd`.
2. **Reciprocal-excess `recipExcess D r` positivity, multiplicativity, and Dirichlet convolution**:
   Prime evaluations `recipExcess_prime` and `one_add_recipExcess_prime`, strict positivity
   `recipExcess_pos`, coprime multiplicativity `recipExcess_mul_coprime`, the Dirichlet divisor-sum
   identities `inv_normDensity_eq_sum_recipExcess` and `inv_normDensity_eq_sum_recipExcess_support`,
   classical linear-sieve evaluations `recipExcess_reciprocalSieveDensity`,
   `selbergSupport_eq_coprimeSqfreeSupport`, `selbergSumG_reciprocalSieveDensity_eq_totientSumG`,
   and `selbergSumG_coprimePrimorial_eq_totientSumG`, scaling invariance of
   `scaledReciprocalDensity` across `normDensity`, `recipExcess`, `selbergSumG`, and
   `selbergQuadForm`, and the positivity and monotonicity bounds `one_le_selbergSumG`,
   `selbergSumG_pos`, and `selbergSumG_mono`.
3. **Exact Möbius linear bijection `λ ↔ y` (`selbergMobiusCoord` and `selbergWeightFromCoord`)**:
   The inverse Möbius transform `selbergWeightFromCoord`, concrete support/boundary/optimal-weight
   producers, the support double-sum Fubini identity `sum_divisors_mul_sum_multiples_support`,
   interval Möbius orthogonality `sum_moebius_support_interval`, the mutual inverse theorems
   `selbergWeightFromCoord_mobiusCoord`, `selbergWeightFromCoord_mobiusCoord_of_support`, and
   `selbergMobiusCoord_weightFromCoord`, and the normalization equivalences
   `sum_mobiusCoord_div_recipExcess_eq_lam_one` and `lam_one_eq_one_iff_sum_mobiusCoord`.
4. **Concrete numerical evaluations at `P = 6` and sharpness of `g(p) < g(1)`**:
   Explicit closed-form evaluations for `P = 6` at `z = 6` and `z = 3` on `reciprocalSieveDensity 6`
   (`selbergSupport_six_six`, `selbergSumG_reciprocalSieveDensity_six`,
   `selbergWeightFromCoord_reciprocalSieveDensity_six`,
   `selbergSumG_reciprocalSieveDensity_six_three`), together with the degeneracy sharpness theorems
   `degeneratePrime_recipExcess_eq_zero` and `degeneratePrime_mobiusCoord_kernel` showing how a
   prime `p ∣ P` with `g(p) = g(1)` annihilates `h(p)` and creates a nontrivial kernel in the
   Möbius coordinate transform.

## Main declarations

* `ProgressionSieve.selbergSupport_dvd_closed`, `ProgressionSieve.selbergSupport_gcd_mem`,
  `ProgressionSieve.normDensity_mul_coprime`, `ProgressionSieve.normDensity_eq_prod_primeFactors`,
  `ProgressionSieve.normDensity_pos`, `ProgressionSieve.normDensity_lcm_mul_gcd`.
* `ProgressionSieve.recipExcess_pos`, `ProgressionSieve.recipExcess_mul_coprime`,
  `ProgressionSieve.inv_normDensity_eq_sum_recipExcess`,
  `ProgressionSieve.recipExcess_reciprocalSieveDensity`,
  `ProgressionSieve.selbergSumG_reciprocalSieveDensity_eq_totientSumG`,
  `ProgressionSieve.recipExcess_scaledReciprocalDensity`, `ProgressionSieve.one_le_selbergSumG`,
  `ProgressionSieve.selbergSumG_pos`, `ProgressionSieve.selbergSumG_mono`.
* `ProgressionSieve.selbergWeightFromCoord`, `ProgressionSieve.selbergWeightFromCoord_mobiusCoord`,
  `ProgressionSieve.selbergMobiusCoord_weightFromCoord`,
  `ProgressionSieve.sum_mobiusCoord_div_recipExcess_eq_lam_one`,
  `ProgressionSieve.lam_one_eq_one_iff_sum_mobiusCoord`.
* `ProgressionSieve.selbergSupport_six_six`,
  `ProgressionSieve.selbergSumG_reciprocalSieveDensity_six`,
  `ProgressionSieve.selbergWeightFromCoord_reciprocalSieveDensity_six`,
  `ProgressionSieve.degeneratePrime_recipExcess_eq_zero`,
  `ProgressionSieve.degeneratePrime_mobiusCoord_kernel`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### Internal Equation Projections for Shared Foundation Carriers -/

private lemma mc_selbergSupport_def (P : ℕ) (z : ℝ) :
    selbergSupport P z = (Finset.Icc 1 ⌊z⌋₊).filter (fun d ↦ Squarefree d ∧ d ∣ P) :=
  rfl

private lemma mc_normDensity_def {P : ℕ} (D : SelbergDensity P) (d : ℕ) :
    normDensity D d = D.g d / D.g 1 :=
  rfl

private lemma mc_recipExcess_def {P : ℕ} (D : SelbergDensity P) (r : ℕ) :
    recipExcess D r = ∏ p ∈ r.primeFactors, (D.g 1 - D.g p) / D.g p :=
  rfl

private lemma mc_selbergSumG_def (P : ℕ) (D : SelbergDensity P) (z : ℝ) :
    selbergSumG P D z = ∑ r ∈ selbergSupport P z, (recipExcess D r)⁻¹ :=
  rfl

private lemma mc_selbergQuadForm_def (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P D z lam =
      ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1) :=
  rfl

private lemma mc_selbergMobiusCoord_def
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) (r : ℕ) :
    selbergMobiusCoord P D z lam r =
      (ArithmeticFunction.moebius r : ℝ) * recipExcess D r *
        ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d * normDensity D d :=
  rfl

private lemma mc_selbergOptWeight_def (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    selbergOptWeight P D z d =
      if d ∈ selbergSupport P z then
        (ArithmeticFunction.moebius d : ℝ) / (normDensity D d * selbergSumG P D z) *
          ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹
      else 0 :=
  rfl

private lemma mc_totientSumG_def (q : ℕ) (z : ℝ) :
    totientSumG q z = ∑ d ∈ coprimeSqfreeSupport q z, (Nat.totient d : ℝ)⁻¹ :=
  rfl

/-! ### 1. Divisor-Closedness and Multiplicative Structure on `selbergSupport P z` -/

/-- The truncated squarefree divisor support `selbergSupport P z` is closed downward under
divisibility: if `d ∈ selbergSupport P z` and `r ∣ d`, then `r ∈ selbergSupport P z`. -/
theorem selbergSupport_dvd_closed {P : ℕ} {z : ℝ} {d r : ℕ}
    (hd : d ∈ selbergSupport P z) (hrd : r ∣ d) :
    r ∈ selbergSupport P z := by
  rw [mem_selbergSupport_iff] at hd ⊢
  obtain ⟨⟨hd_one, hd_le⟩, hd_sq, hdP⟩ := hd
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd_one
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrd hd_pos
  have hr_le_d : r ≤ d := Nat.le_of_dvd hd_pos hrd
  exact ⟨⟨hr_pos, hr_le_d.trans hd_le⟩, hd_sq.squarefree_of_dvd hrd, hrd.trans hdP⟩

/-- The truncated squarefree divisor support `selbergSupport P z` is closed under greatest common
divisors: if `d₁, d₂ ∈ selbergSupport P z`, then `Nat.gcd d₁ d₂ ∈ selbergSupport P z`. -/
theorem selbergSupport_gcd_mem {P : ℕ} {z : ℝ} {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ selbergSupport P z) (hd₂ : d₂ ∈ selbergSupport P z) :
    Nat.gcd d₁ d₂ ∈ selbergSupport P z := by
  rw [mem_selbergSupport_iff] at hd₁ hd₂ ⊢
  obtain ⟨⟨hd₁_one, hd₁_le⟩, hd₁_sq, _⟩ := hd₁
  obtain ⟨⟨hd₂_one, _⟩, _, hd₂P⟩ := hd₂
  have hd₁_pos : 0 < d₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one hd₁_one
  have hd₂_pos : 0 < d₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one hd₂_one
  have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_right d₁ hd₂_pos
  have hgcd_le : Nat.gcd d₁ d₂ ≤ d₁ := Nat.le_of_dvd hd₁_pos (Nat.gcd_dvd_left d₁ d₂)
  refine ⟨⟨hgcd_pos, hgcd_le.trans hd₁_le⟩, ?_, ?_⟩
  · exact hd₁_sq.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
  · exact (Nat.gcd_dvd_right d₁ d₂).trans hd₂P

/-- Monotonicity of `selbergSupport P z` with respect to the truncation threshold `z`. -/
theorem selbergSupport_subset_of_le {P : ℕ} {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    selbergSupport P z₁ ⊆ selbergSupport P z₂ := by
  intro d hd
  rw [mem_selbergSupport_iff] at hd ⊢
  exact ⟨⟨hd.1.1, hd.1.2.trans (Nat.floor_le_floor hz)⟩, hd.2⟩

/-- For every `d ∈ selbergSupport P z`, filtering `selbergSupport P z` to divisors of `d` recovers
the full divisor finset `d.divisors`. -/
theorem filter_dvd_selbergSupport_eq_divisors {P : ℕ} {z : ℝ} {d : ℕ}
    (hd : d ∈ selbergSupport P z) :
    (selbergSupport P z).filter (fun r ↦ r ∣ d) = d.divisors := by
  have hd_mem := hd
  rw [mem_selbergSupport_iff] at hd_mem
  have hd_ne : d ≠ 0 := hd_mem.2.1.ne_zero
  ext r
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨fun h ↦ ⟨h.2, hd_ne⟩, fun h ↦ ⟨selbergSupport_dvd_closed hd h.1, h.1⟩⟩

/-- The least common multiple of two squarefree natural numbers is squarefree, reflecting the
decomposition `Nat.lcm d₁ d₂ = (d₁ / Nat.gcd d₁ d₂) * d₂` into coprime squarefree factors. -/
theorem squarefree_lcm {d₁ d₂ : ℕ} (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂) :
    Squarefree (Nat.lcm d₁ d₂) := by
  set g := Nat.gcd d₁ d₂
  set q := d₁ / g
  have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero hd₁.ne_zero
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
  have hqg_eq : q * g = d₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left d₁ d₂)
  have hsq_qg : Squarefree (q * g) := hqg_eq.symm ▸ hd₁
  have hsq_q : Squarefree q := (Nat.squarefree_mul_iff.mp hsq_qg).2.1
  have hcop_qd₂ : Nat.Coprime q d₂ := Nat.coprime_div_gcd_of_squarefree hd₁
  have hlcm_mul : (q * d₂) * g = Nat.lcm d₁ d₂ * g := by
    calc (q * d₂) * g
        = (q * g) * d₂ := mul_right_comm q d₂ g
      _ = d₁ * d₂ := by rw [hqg_eq]
      _ = g * Nat.lcm d₁ d₂ := (Nat.gcd_mul_lcm d₁ d₂).symm
      _ = Nat.lcm d₁ d₂ * g := mul_comm g (Nat.lcm d₁ d₂)
  have hlcm_eq : Nat.lcm d₁ d₂ = q * d₂ := (Nat.eq_of_mul_eq_mul_right hg_pos hlcm_mul).symm
  rw [hlcm_eq]
  exact (Nat.squarefree_mul hcop_qd₂).mpr ⟨hsq_q, hd₂⟩

/-- Multiplicativity of the normalized density `normDensity D` on coprime squarefree divisors of
the sifting modulus `P`. -/
theorem normDensity_mul_coprime {P : ℕ} (D : SelbergDensity P) {m n : ℕ}
    (hm : Squarefree m) (hn : Squarefree n) (hmP : m ∣ P) (hnP : n ∣ P)
    (hmn : Nat.Coprime m n) :
    normDensity D (m * n) = normDensity D m * normDensity D n := by
  rw [mc_normDensity_def, mc_normDensity_def, mc_normDensity_def]
  have hg1 : D.g 1 ≠ 0 := D.g_one_pos.ne'
  have hmul : D.g (m * n) * D.g 1 = D.g m * D.g n := D.mul_coprime hm hn hmP hnP hmn
  rw [div_mul_div_comm, ← hmul, mul_div_mul_right _ _ hg1]

private lemma mc_prod_primes_normDensity {P : ℕ} (D : SelbergDensity P) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ P) :
    Squarefree (∏ p ∈ s, p) ∧
      (∏ p ∈ s, p) ∣ P ∧
      normDensity D (∏ p ∈ s, p) = ∏ p ∈ s, normDensity D p := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨squarefree_one, one_dvd P, ?_⟩
    simp only [Finset.prod_empty, normDensity_one]
  | @insert q t hq_notMem ih =>
    have hq : q.Prime ∧ q ∣ P := hs q (Finset.mem_insert_self q t)
    have ht : ∀ p ∈ t, p.Prime ∧ p ∣ P := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    obtain ⟨hsq_t, hdvd_t, hprod_t⟩ := ih ht
    have hcop : Nat.Coprime q (∏ p ∈ t, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime : p.Prime := (ht p hp).1
      have hqp_ne : q ≠ p := fun h_eq ↦ hq_notMem (h_eq ▸ hp)
      exact (Nat.coprime_primes hq.1 hp_prime).mpr hqp_ne
    rw [Finset.prod_insert hq_notMem, Finset.prod_insert hq_notMem]
    have hsq_ins : Squarefree (q * ∏ p ∈ t, p) :=
      (Nat.squarefree_mul hcop).mpr ⟨hq.1.squarefree, hsq_t⟩
    have hdvd_ins : (q * ∏ p ∈ t, p) ∣ P :=
      hcop.mul_dvd_of_dvd_of_dvd hq.2 hdvd_t
    refine ⟨hsq_ins, hdvd_ins, ?_⟩
    rw [normDensity_mul_coprime D hq.1.squarefree hsq_t hq.2 hdvd_t hcop, hprod_t]

/-- Prime-factor product formula `g̃(d) = ∏_{p ∈ d.primeFactors} g̃(p)` for every squarefree divisor
`d ∣ P` (Friedlander–Iwaniec, *Opera de Cribro*, §7.1). -/
theorem normDensity_eq_prod_primeFactors {P : ℕ} (D : SelbergDensity P) {d : ℕ}
    (hd : Squarefree d) (hdP : d ∣ P) :
    normDensity D d = ∏ p ∈ d.primeFactors, normDensity D p := by
  have hs : ∀ p ∈ d.primeFactors, p.Prime ∧ p ∣ P := by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hdP⟩
  have hprod := (mc_prod_primes_normDensity D d.primeFactors hs).2.2
  rwa [Nat.prod_primeFactors_of_squarefree hd] at hprod

/-- Strict positivity `0 < normDensity D d` on every squarefree divisor `d ∣ P`. -/
theorem normDensity_pos {P : ℕ} (D : SelbergDensity P) {d : ℕ}
    (hd : Squarefree d) (hdP : d ∣ P) :
    0 < normDensity D d := by
  rw [normDensity_eq_prod_primeFactors D hd hdP]
  apply Finset.prod_pos
  intro p hp
  rw [mc_normDensity_def]
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpP : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hdP
  exact div_pos (D.prime_pos hp_prime hpP) D.g_one_pos

/-- Strict upper bound `normDensity D p < 1` at every prime divisor `p ∣ P`. -/
theorem normDensity_lt_one_of_prime {P : ℕ} (D : SelbergDensity P) {p : ℕ}
    (hp : p.Prime) (hpP : p ∣ P) :
    normDensity D p < 1 := by
  rw [mc_normDensity_def]
  exact (div_lt_one D.g_one_pos).mpr (D.prime_lt_one hp hpP)

/-- Upper bound `normDensity D d ≤ 1` for every squarefree divisor `d ∣ P`. -/
theorem normDensity_le_one {P : ℕ} (D : SelbergDensity P) {d : ℕ}
    (hd : Squarefree d) (hdP : d ∣ P) :
    normDensity D d ≤ 1 := by
  rw [normDensity_eq_prod_primeFactors D hd hdP]
  have hs : ∀ p ∈ d.primeFactors, 0 ≤ normDensity D p ∧ normDensity D p ≤ 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpP : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hdP
    rw [mc_normDensity_def]
    refine ⟨le_of_lt (div_pos (D.prime_pos hp_prime hpP) D.g_one_pos), ?_⟩
    exact le_of_lt ((div_lt_one D.g_one_pos).mpr (D.prime_lt_one hp_prime hpP))
  revert hs
  refine Finset.induction_on d.primeFactors (by norm_num) ?_
  intro q t hq_notMem ih hqt
  rw [Finset.prod_insert hq_notMem]
  have hq := hqt q (Finset.mem_insert_self q t)
  have ht : ∀ p ∈ t, 0 ≤ normDensity D p ∧ normDensity D p ≤ 1 :=
    fun p hp ↦ hqt p (Finset.mem_insert_of_mem hp)
  have hprod_nonneg : 0 ≤ ∏ p ∈ t, normDensity D p :=
    Finset.prod_nonneg fun p hp ↦ (ht p hp).1
  nlinarith [ih ht, hq.1, hq.2, hprod_nonneg]

/-- Least-common-multiple factorization `g([d₁, d₂]) / g(1) = g̃(d₁) g̃(d₂) / g̃((d₁, d₂))` for
squarefree divisors `d₁, d₂ ∣ P`, reducing off-diagonal couplings in `selbergQuadForm` to greatest
common divisors (Friedlander–Iwaniec, *Opera de Cribro*, Eq. (7.5)). -/
theorem normDensity_lcm_mul_gcd {P : ℕ} (D : SelbergDensity P) {d₁ d₂ : ℕ}
    (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂) (hd₁P : d₁ ∣ P) (hd₂P : d₂ ∣ P) :
    D.g (Nat.lcm d₁ d₂) / D.g 1 =
      normDensity D d₁ * normDensity D d₂ / normDensity D (Nat.gcd d₁ d₂) := by
  rw [← mc_normDensity_def]
  set g := Nat.gcd d₁ d₂
  set q := d₁ / g
  have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero hd₁.ne_zero
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
  have hg_dvd₁ : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hqg_eq : q * g = d₁ := Nat.div_mul_cancel hg_dvd₁
  have hsq_qg : Squarefree (q * g) := hqg_eq.symm ▸ hd₁
  obtain ⟨hcop_qg, hsq_q, hsq_g⟩ := Nat.squarefree_mul_iff.mp hsq_qg
  have hcop_qd₂ : Nat.Coprime q d₂ := Nat.coprime_div_gcd_of_squarefree hd₁
  have hq_dvd_d₁ : q ∣ d₁ := ⟨g, hqg_eq.symm⟩
  have hqP : q ∣ P := hq_dvd_d₁.trans hd₁P
  have hgP : g ∣ P := hg_dvd₁.trans hd₁P
  have hlcm_mul : (q * d₂) * g = Nat.lcm d₁ d₂ * g := by
    calc (q * d₂) * g
        = (q * g) * d₂ := mul_right_comm q d₂ g
      _ = d₁ * d₂ := by rw [hqg_eq]
      _ = g * Nat.lcm d₁ d₂ := (Nat.gcd_mul_lcm d₁ d₂).symm
      _ = Nat.lcm d₁ d₂ * g := mul_comm g (Nat.lcm d₁ d₂)
  have hlcm_eq : Nat.lcm d₁ d₂ = q * d₂ := (Nat.eq_of_mul_eq_mul_right hg_pos hlcm_mul).symm
  have hd₁_norm : normDensity D d₁ = normDensity D q * normDensity D g := by
    rw [← hqg_eq]
    exact normDensity_mul_coprime D hsq_q hsq_g hqP hgP hcop_qg
  have hlcm_norm : normDensity D (Nat.lcm d₁ d₂) = normDensity D q * normDensity D d₂ := by
    rw [hlcm_eq]
    exact normDensity_mul_coprime D hsq_q hd₂ hqP hd₂P hcop_qd₂
  have hg_ne : normDensity D g ≠ 0 := (normDensity_pos D hsq_g hgP).ne'
  rw [hlcm_norm, hd₁_norm]
  calc normDensity D q * normDensity D d₂
      = (normDensity D q * normDensity D d₂) * normDensity D g / normDensity D g := by
        rw [mul_div_cancel_right₀ _ hg_ne]
    _ = normDensity D q * normDensity D g * normDensity D d₂ / normDensity D g := by
        rw [mul_right_comm (normDensity D q) (normDensity D d₂) (normDensity D g)]

/-! ### 2. Reciprocal-Excess Positivity, Multiplicativity, and Dirichlet Convolution -/

/-- Prime evaluation `recipExcess D p = (g(1) - g(p)) / g(p)` at any prime `p`. -/
theorem recipExcess_prime {P : ℕ} (D : SelbergDensity P) {p : ℕ} (hp : p.Prime) :
    recipExcess D p = (D.g 1 - D.g p) / D.g p := by
  rw [mc_recipExcess_def, hp.primeFactors, Finset.prod_singleton]

/-- Local Euler-factor identity `1 + h(p) = g̃(p)⁻¹` at every prime divisor `p ∣ P`. -/
theorem one_add_recipExcess_prime {P : ℕ} (D : SelbergDensity P) {p : ℕ}
    (hp : p.Prime) (hpP : p ∣ P) :
    1 + recipExcess D p = (normDensity D p)⁻¹ := by
  rw [recipExcess_prime D hp, mc_normDensity_def, inv_div]
  have hgp : D.g p ≠ 0 := (D.prime_pos hp hpP).ne'
  field_simp [hgp]
  ring

/-- Strict positivity `0 < recipExcess D r` for every squarefree divisor `r ∣ P`, driven directly
by the non-degeneracy bounds `0 < g(p) < g(1)` on prime divisors `p ∣ P`. -/
theorem recipExcess_pos {P : ℕ} (D : SelbergDensity P) {r : ℕ}
    (hr : Squarefree r) (hrP : r ∣ P) :
    0 < recipExcess D r := by
  rw [mc_recipExcess_def]
  apply Finset.prod_pos
  intro p hp
  rw [Nat.mem_primeFactors_of_ne_zero hr.ne_zero] at hp
  have hpP : p ∣ P := hp.2.trans hrP
  have hgp_pos : 0 < D.g p := D.prime_pos hp.1 hpP
  have hsub_pos : 0 < D.g 1 - D.g p := sub_pos.mpr (D.prime_lt_one hp.1 hpP)
  exact div_pos hsub_pos hgp_pos

/-- Multiplicativity `h(m * n) = h(m) * h(n)` of `recipExcess D` on coprime natural numbers. -/
theorem recipExcess_mul_coprime {P : ℕ} (D : SelbergDensity P) {m n : ℕ}
    (hmn : Nat.Coprime m n) :
    recipExcess D (m * n) = recipExcess D m * recipExcess D n := by
  rw [mc_recipExcess_def, mc_recipExcess_def, mc_recipExcess_def, Nat.Coprime.primeFactors_mul hmn]
  exact Finset.prod_union hmn.disjoint_primeFactors

/-- Dirichlet divisor-sum identity `g̃(d)⁻¹ = ∑_{r ∈ d.divisors} h(r)` for every squarefree divisor
`d ∣ P` (Friedlander–Iwaniec, *Opera de Cribro*, Eq. (7.6)). -/
theorem inv_normDensity_eq_sum_recipExcess {P : ℕ} (D : SelbergDensity P) {d : ℕ}
    (hd : Squarefree d) (hdP : d ∣ P) :
    (normDensity D d)⁻¹ = ∑ r ∈ d.divisors, recipExcess D r := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if n = 0 then 0 else recipExcess D n, ite_eq_left rfl⟩
  have hf_mult : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨?_, ?_⟩
    · change (if (1 : ℕ) = 0 then (0 : ℝ) else recipExcess D 1) = 1
      simp only [one_ne_zero, ↓reduceIte, recipExcess_one]
    · intro m n hm hn hmn
      have hmn_ne : m * n ≠ 0 := mul_ne_zero hm hn
      change (if m * n = 0 then (0 : ℝ) else recipExcess D (m * n)) =
        (if m = 0 then (0 : ℝ) else recipExcess D m) *
          (if n = 0 then (0 : ℝ) else recipExcess D n)
      simp only [hm, hn, hmn_ne, ↓reduceIte]
      exact recipExcess_mul_coprime D hmn
  have hprod_eq : ∏ p ∈ d.primeFactors, (1 + f p) = ∑ r ∈ d.divisors, f r :=
    hf_mult.prodPrimeFactors_one_add_of_squarefree hd
  have hrhs : ∑ r ∈ d.divisors, f r = ∑ r ∈ d.divisors, recipExcess D r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr_ne : r ≠ 0 := (Nat.pos_of_mem_divisors hr).ne'
    change (if r = 0 then (0 : ℝ) else recipExcess D r) = recipExcess D r
    simp only [hr_ne, ↓reduceIte]
  have hlhs : ∏ p ∈ d.primeFactors, (1 + f p) = (normDensity D d)⁻¹ := by
    rw [normDensity_eq_prod_primeFactors D hd hdP, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpP : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hdP
    have hp_ne : p ≠ 0 := hp_prime.ne_zero
    have hfp : f p = recipExcess D p := by
      change (if p = 0 then (0 : ℝ) else recipExcess D p) = recipExcess D p
      simp only [hp_ne, ↓reduceIte]
    rw [hfp, one_add_recipExcess_prime D hp_prime hpP]
  rw [← hlhs, hprod_eq, hrhs]

/-- Support-restricted Dirichlet convolution `g̃(d)⁻¹ = ∑_{r ∈ selbergSupport P z, r ∣ d} h(r)` for
every `d ∈ selbergSupport P z`, obtained by downward divisor-closedness of `selbergSupport P z`. -/
theorem inv_normDensity_eq_sum_recipExcess_support {P : ℕ} (D : SelbergDensity P) {z : ℝ} {d : ℕ}
    (hd : d ∈ selbergSupport P z) :
    (normDensity D d)⁻¹ =
      ∑ r ∈ (selbergSupport P z).filter (fun r ↦ r ∣ d), recipExcess D r := by
  rw [filter_dvd_selbergSupport_eq_divisors hd]
  rw [mem_selbergSupport_iff] at hd
  exact inv_normDensity_eq_sum_recipExcess D hd.2.1 hd.2.2

/-- For the classical linear-sieve reciprocal density `g(d) = d⁻¹`, the reciprocal-excess factor on
any squarefree `r` equals Euler's totient `φ(r)`. -/
theorem recipExcess_reciprocalSieveDensity (P : ℕ) {r : ℕ} (hr : Squarefree r) :
    recipExcess (reciprocalSieveDensity P) r = (Nat.totient r : ℝ) := by
  rw [mc_recipExcess_def]
  have htot : r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul r, Nat.prod_primeFactors_of_squarefree hr]
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr.ne_zero
    rw [Nat.div_self hr_pos, one_mul]
  rw [htot, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
  rw [Nat.cast_one, inv_one, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
  field_simp [hp_ne]

/-- Whenever the prime divisors of `P` up to `⌊z⌋₊` coincide with the primes up to `⌊z⌋₊` coprime
to `q`, the Selberg support `selbergSupport P z` equals `coprimeSqfreeSupport q z`. -/
theorem selbergSupport_eq_coprimeSqfreeSupport {P q : ℕ} {z : ℝ}
    (hPq : ∀ ⦃p : ℕ⦄, p.Prime → p ≤ ⌊z⌋₊ → (p ∣ P ↔ Nat.Coprime p q)) :
    selbergSupport P z = coprimeSqfreeSupport q z := by
  ext d
  rw [mem_selbergSupport_iff, mem_coprimeSqfreeSupport_iff]
  refine ⟨fun ⟨hbd, hd_sq, hdP⟩ ↦ ⟨hbd, hd_sq, ?_⟩, fun ⟨hbd, hd_sq, hdq⟩ ↦ ⟨hbd, hd_sq, ?_⟩⟩
  · rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
    apply Nat.Coprime.prod_left
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hbd.1
    have hp_le : p ≤ ⌊z⌋₊ := (Nat.le_of_dvd hd_pos hpd).trans hbd.2
    exact (hPq hp_prime hp_le).mp (hpd.trans hdP)
  · rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
    have hs : ∀ p ∈ d.primeFactors, p.Prime ∧ p ∣ P := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hbd.1
      have hp_le : p ≤ ⌊z⌋₊ := (Nat.le_of_dvd hd_pos hpd).trans hbd.2
      exact ⟨hp_prime, (hPq hp_prime hp_le).mpr (hdq.coprime_dvd_left hpd)⟩
    exact (mc_prod_primes_normDensity (reciprocalSieveDensity P) d.primeFactors hs).2.1

/-- On any sifting modulus `P` whose prime divisors `p ≤ ⌊z⌋₊` are precisely the primes coprime to
`q`, the Selberg summatory function `selbergSumG P (reciprocalSieveDensity P) z` coincides with the
totient summatory function `totientSumG q z` (Friedlander–Iwaniec, *Opera de Cribro*, §7.4). -/
theorem selbergSumG_reciprocalSieveDensity_eq_totientSumG {P q : ℕ} {z : ℝ}
    (hPq : ∀ ⦃p : ℕ⦄, p.Prime → p ≤ ⌊z⌋₊ → (p ∣ P ↔ Nat.Coprime p q)) :
    selbergSumG P (reciprocalSieveDensity P) z = totientSumG q z := by
  rw [mc_selbergSumG_def, mc_totientSumG_def, selbergSupport_eq_coprimeSqfreeSupport hPq]
  apply Finset.sum_congr rfl
  intro d hd
  rw [mem_coprimeSqfreeSupport_iff] at hd
  rw [recipExcess_reciprocalSieveDensity P hd.2.1]

/-- Concrete coprime-filtered primorial evaluation: for `P = ∏_{p ≤ z, p prime, (p, q) = 1} p`,
`selbergSumG P (reciprocalSieveDensity P) z` equals `totientSumG q z` unconditionally. -/
theorem selbergSumG_coprimePrimorial_eq_totientSumG (q : ℕ) (z : ℝ) :
    let P := ∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun p ↦ p.Prime ∧ Nat.Coprime p q), p
    selbergSumG P (reciprocalSieveDensity P) z = totientSumG q z := by
  intro P
  apply selbergSumG_reciprocalSieveDensity_eq_totientSumG
  intro p hp hp_le
  set s := (Finset.Icc 1 ⌊z⌋₊).filter (fun r ↦ r.Prime ∧ Nat.Coprime r q)
  have hs_primes : ∀ r ∈ s, r.Prime := fun r hr ↦ (Finset.mem_filter.mp hr).2.1
  have hp_dvd_iff : p ∣ P ↔ p ∈ s := by
    refine ⟨fun hdvd ↦ ?_, fun hmem ↦ Finset.dvd_prod_of_mem _ hmem⟩
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr ↦ (hs_primes r hr).ne_zero
    have hmem_pf : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hP_ne⟩
    rwa [Nat.primeFactors_prod hs_primes] at hmem_pf
  rw [hp_dvd_iff, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2.2, fun hcop ↦ ⟨⟨hp.one_le, hp_le⟩, hp, hcop⟩⟩

/-- Scaling invariance of `normDensity`: multiplying `g(d) = d⁻¹` by any positive scale `c > 0`
leaves `normDensity` unchanged. -/
theorem normDensity_scaledReciprocalDensity (c : ℝ) (hc : 0 < c) (P d : ℕ) :
    normDensity (scaledReciprocalDensity c hc P) d =
      normDensity (reciprocalSieveDensity P) d := by
  rw [mc_normDensity_def, mc_normDensity_def]
  rw [scaledReciprocalDensity_apply, scaledReciprocalDensity_apply]
  rw [reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
  have hc_ne : c ≠ 0 := hc.ne'
  rw [Nat.cast_one, div_one, inv_one, div_one, div_right_comm, div_self hc_ne, one_div]

/-- Scaling invariance of `recipExcess`: `scaledReciprocalDensity c hc P` has the exact same
reciprocal-excess factors `h(r)` as `reciprocalSieveDensity P`. -/
theorem recipExcess_scaledReciprocalDensity (c : ℝ) (hc : 0 < c) (P r : ℕ) :
    recipExcess (scaledReciprocalDensity c hc P) r =
      recipExcess (reciprocalSieveDensity P) r := by
  rw [mc_recipExcess_def, mc_recipExcess_def]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hc_ne : c ≠ 0 := hc.ne'
  rw [scaledReciprocalDensity_apply, scaledReciprocalDensity_apply]
  rw [reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
  rw [Nat.cast_one, div_one, inv_one]
  field_simp [hc_ne, hp_ne]

/-- Scaling invariance of `selbergSumG`: `scaledReciprocalDensity c hc P` yields the exact same
summatory denominator `G` as `reciprocalSieveDensity P`. -/
theorem selbergSumG_scaledReciprocalDensity (c : ℝ) (hc : 0 < c) (P : ℕ) (z : ℝ) :
    selbergSumG P (scaledReciprocalDensity c hc P) z =
      selbergSumG P (reciprocalSieveDensity P) z := by
  rw [mc_selbergSumG_def, mc_selbergSumG_def]
  apply Finset.sum_congr rfl
  intro r _
  rw [recipExcess_scaledReciprocalDensity c hc P r]

/-- Scaling invariance of `selbergQuadForm`: `scaledReciprocalDensity c hc P` yields the exact same
normalized quadratic form `Q(λ)` as `reciprocalSieveDensity P`. -/
theorem selbergQuadForm_scaledReciprocalDensity
    (c : ℝ) (hc : 0 < c) (P : ℕ) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P (scaledReciprocalDensity c hc P) z lam =
      selbergQuadForm P (reciprocalSieveDensity P) z lam := by
  rw [mc_selbergQuadForm_def, mc_selbergQuadForm_def]
  apply Finset.sum_congr rfl
  intro d₁ _
  apply Finset.sum_congr rfl
  intro d₂ _
  have hnorm := normDensity_scaledReciprocalDensity c hc P (Nat.lcm d₁ d₂)
  rw [mc_normDensity_def, mc_normDensity_def] at hnorm
  rw [hnorm]

/-- Lower bound `1 ≤ selbergSumG P D z` for every `z ≥ 1`, coming from the `r = 1` summand
`h(1)⁻¹ = 1` together with positivity `h(r) > 0` on `selbergSupport P z`. -/
theorem one_le_selbergSumG (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ selbergSumG P D z := by
  rw [mc_selbergSumG_def]
  have h1_mem : 1 ∈ selbergSupport P z := one_mem_selbergSupport P hz
  have hnonneg : ∀ r ∈ selbergSupport P z, 0 ≤ (recipExcess D r)⁻¹ := by
    intro r hr
    rw [mem_selbergSupport_iff] at hr
    exact inv_nonneg.mpr (le_of_lt (recipExcess_pos D hr.2.1 hr.2.2))
  calc (1 : ℝ)
      = (recipExcess D 1)⁻¹ := by rw [recipExcess_one, inv_one]
    _ ≤ ∑ r ∈ selbergSupport P z, (recipExcess D r)⁻¹ :=
        Finset.single_le_sum hnonneg h1_mem

/-- Strict positivity `0 < selbergSumG P D z` for every `z ≥ 1`. -/
theorem selbergSumG_pos (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    0 < selbergSumG P D z :=
  lt_of_lt_of_le zero_lt_one (one_le_selbergSumG P D hz)

/-- Monotonicity of `selbergSumG P D z` with respect to the truncation level `z`. -/
theorem selbergSumG_mono (P : ℕ) (D : SelbergDensity P) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    selbergSumG P D z₁ ≤ selbergSumG P D z₂ := by
  rw [mc_selbergSumG_def, mc_selbergSumG_def]
  apply Finset.sum_le_sum_of_subset_of_nonneg (selbergSupport_subset_of_le hz)
  intro r hr _
  rw [mem_selbergSupport_iff] at hr
  exact inv_nonneg.mpr (le_of_lt (recipExcess_pos D hr.2.1 hr.2.2))

/-! ### 3. Exact Möbius Linear Bijection `λ ↔ y` -/

/-- Inverse Möbius coordinate transform reconstructing Selberg sieve weights `λ_d` on
`selbergSupport P z` from diagonal coordinates `y_r` via
`λ_d = (μ(d) / g̃(d)) ∑_{r ∈ selbergSupport P z, d ∣ r} y_r / h(r)` and `0` outside
`selbergSupport P z` (Friedlander–Iwaniec, *Opera de Cribro*, Eq. (7.8)). -/
@[expose]
def selbergWeightFromCoord
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∈ selbergSupport P z then
    (ArithmeticFunction.moebius d : ℝ) / normDensity D d *
      ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), y r / recipExcess D r
  else 0

/-- Evaluation of `selbergWeightFromCoord` inside `selbergSupport P z`. -/
theorem selbergWeightFromCoord_of_mem
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (y : ℕ → ℝ) {d : ℕ}
    (hd : d ∈ selbergSupport P z) :
    selbergWeightFromCoord P D z y d =
      (ArithmeticFunction.moebius d : ℝ) / normDensity D d *
        ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), y r / recipExcess D r :=
  ite_eq_left hd

/-- Outside `selbergSupport P z`, `selbergWeightFromCoord` vanishes identically. -/
@[scoped simp]
theorem selbergWeightFromCoord_of_notMem
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (y : ℕ → ℝ) {d : ℕ}
    (hd : d ∉ selbergSupport P z) :
    selbergWeightFromCoord P D z y d = 0 :=
  ite_eq_right hd

/-- Concrete producer 1: the zero coordinate vector maps to the zero weight vector. -/
@[scoped simp]
theorem selbergWeightFromCoord_zero (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    selbergWeightFromCoord P D z 0 d = 0 := by
  unfold selbergWeightFromCoord
  split_ifs
  · simp
  · rfl

/-- Evaluation of `selbergWeightFromCoord` at `d = 1` when `1 ≤ z`:
`λ_1(y) = ∑_{r ∈ selbergSupport P z} y_r / h(r)` (Friedlander–Iwaniec, *Opera de Cribro*,
Eq. (7.9)). -/
theorem selbergWeightFromCoord_one
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) (y : ℕ → ℝ) :
    selbergWeightFromCoord P D z y 1 =
      ∑ r ∈ selbergSupport P z, y r / recipExcess D r := by
  rw [selbergWeightFromCoord_of_mem P D z y (one_mem_selbergSupport P hz)]
  have hfilter : (selbergSupport P z).filter (fun r ↦ 1 ∣ r) = selbergSupport P z := by
    apply Finset.filter_true_of_mem
    intro r _
    exact one_dvd r
  rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, normDensity_one, div_one, one_mul]
  rw [hfilter]

/-- Concrete producer 2: choosing the constant coordinate vector `y_r = G(P, D, z)⁻¹` in
`selbergWeightFromCoord` recovers `selbergOptWeight` at every `d : ℕ`. -/
theorem selbergWeightFromCoord_const_inv_selbergSumG
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    selbergWeightFromCoord P D z (fun _ ↦ (selbergSumG P D z)⁻¹) d =
      selbergOptWeight P D z d := by
  rw [mc_selbergOptWeight_def]
  unfold selbergWeightFromCoord
  split_ifs with hd
  · have hsum :
        ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
          (selbergSumG P D z)⁻¹ / recipExcess D r =
        (selbergSumG P D z)⁻¹ *
          ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [div_eq_mul_inv]
    rw [hsum]
    ring
  · rfl

/-- Divisor-multiple Fubini identity on `selbergSupport P z`: swapping an outer sum over multiples
`d` of `a` with an inner sum over multiples `k` of `d` produces an inner interval sum over
`a ∣ d ∧ d ∣ k`. -/
theorem sum_divisors_mul_sum_multiples_support
    (P : ℕ) (z : ℝ) (f g : ℕ → ℝ) (a : ℕ) :
    ∑ d ∈ (selbergSupport P z).filter (fun d ↦ a ∣ d),
      f d * ∑ k ∈ (selbergSupport P z).filter (fun k ↦ d ∣ k), g k =
    ∑ k ∈ (selbergSupport P z).filter (fun k ↦ a ∣ k),
      g k * ∑ d ∈ (selbergSupport P z).filter (fun d ↦ a ∣ d ∧ d ∣ k), f d := by
  set S := selbergSupport P z
  have hlhs :
      ∑ d ∈ S.filter (fun d ↦ a ∣ d), f d * ∑ k ∈ S.filter (fun k ↦ d ∣ k), g k =
        ∑ d ∈ S, ∑ k ∈ S, if a ∣ d ∧ d ∣ k then f d * g k else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases had : a ∣ d
    · simp only [had, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    · simp only [had, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hrhs :
      ∑ k ∈ S.filter (fun k ↦ a ∣ k),
        g k * ∑ d ∈ S.filter (fun d ↦ a ∣ d ∧ d ∣ k), f d =
      ∑ k ∈ S, ∑ d ∈ S, if a ∣ d ∧ d ∣ k then f d * g k else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hak : a ∣ k
    · rw [ite_eq_left hak, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hcond : a ∣ d ∧ d ∣ k
      · rw [ite_eq_left hcond, ite_eq_left hcond, mul_comm]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
    · rw [ite_eq_right hak]
      symm
      apply Finset.sum_eq_zero
      intro d _
      have hnot : ¬ (a ∣ d ∧ d ∣ k) := fun h ↦ hak (h.1.trans h.2)
      exact ite_eq_right hnot
  rw [hlhs, hrhs, Finset.sum_comm]

private lemma mc_sum_divisors_moebius (m : ℕ) :
    ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℝ) = if m = 1 then 1 else 0 := by
  have hmul :
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m =
      (1 : ArithmeticFunction ℝ) m := by
    rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmul
  simpa using hmul

private lemma mc_moebius_sq_real {d : ℕ} (hd : Squarefree d) :
    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius d : ℝ) = 1 := by
  have hsq : ArithmeticFunction.moebius d ^ 2 = 1 :=
    ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
  have hcast : ((ArithmeticFunction.moebius d ^ 2 : ℤ) : ℝ) = 1 := by
    exact_mod_cast hsq
  simpa [sq] using hcast

/-- Interval Möbius orthogonality on `selbergSupport P z`: for `d, k ∈ selbergSupport P z` with
`d ∣ k`, summing `μ(r)` over `r ∈ selbergSupport P z` satisfying `d ∣ r ∧ r ∣ k` yields `μ(d)` if
`k = d` and `0` otherwise. -/
theorem sum_moebius_support_interval {P : ℕ} {z : ℝ} {d k : ℕ}
    (hd : d ∈ selbergSupport P z) (hk : k ∈ selbergSupport P z) (hdk : d ∣ k) :
    ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r ∧ r ∣ k),
      (ArithmeticFunction.moebius r : ℝ) =
    if k = d then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hd_mem := hd
  have hk_mem := hk
  rw [mem_selbergSupport_iff] at hd_mem hk_mem
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd_mem.1.1
  have hk_sq : Squarefree k := hk_mem.2.1
  have hk_ne : k ≠ 0 := hk_sq.ne_zero
  have hset :
      (selbergSupport P z).filter (fun r ↦ d ∣ r ∧ r ∣ k) =
        k.divisors.filter (fun r ↦ d ∣ r) := by
    ext r
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun h ↦ ⟨⟨h.2.2, hk_ne⟩, h.2.1⟩, fun h ↦ ?_⟩
    exact ⟨selbergSupport_dvd_closed hk h.1.1, h.2, h.1.1⟩
  rw [hset]
  set m := k / d
  have hdm_eq : d * m = k := Nat.mul_div_cancel' hdk
  have hm_ne : m ≠ 0 := right_ne_zero_of_mul (hdm_eq.symm ▸ hk_ne)
  have hcop_dm : Nat.Coprime d m :=
    (Nat.squarefree_mul_iff.mp (hdm_eq.symm ▸ hk_sq)).1
  have hbij :
      ∑ e ∈ m.divisors, (ArithmeticFunction.moebius (d * e) : ℝ) =
        ∑ r ∈ k.divisors.filter (fun r ↦ d ∣ r), (ArithmeticFunction.moebius r : ℝ) := by
    refine Finset.sum_bij (fun e _ ↦ d * e) ?_ ?_ ?_ ?_
    · intro e he
      rw [Nat.mem_divisors] at he
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdm_eq ▸ mul_dvd_mul_left d he.1, hk_ne⟩, dvd_mul_right d e⟩
    · intro e₁ _ e₂ _ h_eq
      exact Nat.mul_left_cancel hd_pos h_eq
    · intro r hr
      rw [Finset.mem_filter, Nat.mem_divisors] at hr
      obtain ⟨e, rfl⟩ := hr.2
      have hem : e ∣ m := (mul_dvd_mul_iff_left hd_pos.ne').mp (hdm_eq.symm ▸ hr.1.1)
      exact ⟨e, Nat.mem_divisors.mpr ⟨hem, hm_ne⟩, rfl⟩
    · intro _ _
      rfl
  rw [← hbij]
  have hmult :
      ∑ e ∈ m.divisors, (ArithmeticFunction.moebius (d * e) : ℝ) =
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hcop_de : Nat.Coprime d e := hcop_dm.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
    have hm_int :
        ArithmeticFunction.moebius (d * e) =
          ArithmeticFunction.moebius d * ArithmeticFunction.moebius e :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_de
    exact_mod_cast hm_int
  rw [hmult, mc_sum_divisors_moebius m]
  have hm_one_iff : m = 1 ↔ k = d := by
    refine ⟨fun hm1 ↦ ?_, fun hkd ↦ ?_⟩
    · rw [← hdm_eq, hm1, mul_one]
    · apply Nat.mul_left_cancel hd_pos
      rw [hdm_eq, mul_one, hkd]
  by_cases hkd : k = d
  · have hm1 : m = 1 := hm_one_iff.mpr hkd
    simp only [hkd, hm1, ↓reduceIte, mul_one]
  · have hm1 : m ≠ 1 := fun h ↦ hkd (hm_one_iff.mp h)
    simp only [hkd, hm1, ↓reduceIte, mul_zero]

/-- Left Möbius inversion (`λ ↦ y ↦ λ`): for every `d ∈ selbergSupport P z` and any weight
function `lam : ℕ → ℝ`, reconstructing weights from `selbergMobiusCoord P D z lam` recovers
`lam d` identically (Friedlander–Iwaniec, *Opera de Cribro*, Eqs. (7.7)–(7.8)). -/
theorem selbergWeightFromCoord_mobiusCoord
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) {d : ℕ}
    (hd : d ∈ selbergSupport P z) :
    selbergWeightFromCoord P D z (selbergMobiusCoord P D z lam) d = lam d := by
  rw [selbergWeightFromCoord_of_mem P D z _ hd]
  have hd_mem := hd
  rw [mem_selbergSupport_iff] at hd_mem
  have hd_sq : Squarefree d := hd_mem.2.1
  have hdP : d ∣ P := hd_mem.2.2
  have hg_ne : normDensity D d ≠ 0 := (normDensity_pos D hd_sq hdP).ne'
  have hinner :
      ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
        selbergMobiusCoord P D z lam r / recipExcess D r =
      ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r),
        (ArithmeticFunction.moebius r : ℝ) *
          ∑ k ∈ (selbergSupport P z).filter (fun k ↦ r ∣ k), lam k * normDensity D k := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_filter, mem_selbergSupport_iff] at hr
    have hr_ne : recipExcess D r ≠ 0 := (recipExcess_pos D hr.1.2.1 hr.1.2.2).ne'
    rw [mc_selbergMobiusCoord_def]
    field_simp [hr_ne]
  rw [hinner, sum_divisors_mul_sum_multiples_support]
  have hcollapse :
      ∑ k ∈ (selbergSupport P z).filter (fun k ↦ d ∣ k),
        lam k * normDensity D k *
          ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r ∧ r ∣ k),
            (ArithmeticFunction.moebius r : ℝ) =
      lam d * normDensity D d * (ArithmeticFunction.moebius d : ℝ) := by
    have hd_filt : d ∈ (selbergSupport P z).filter (fun k ↦ d ∣ k) :=
      Finset.mem_filter.mpr ⟨hd, dvd_rfl⟩
    rw [Finset.sum_eq_single d]
    · rw [sum_moebius_support_interval hd hd dvd_rfl, ite_eq_left rfl]
    · intro k hk hkd
      rw [Finset.mem_filter] at hk
      rw [sum_moebius_support_interval hd hk.1 hk.2, ite_eq_right hkd, mul_zero]
    · intro hd_absurd
      exact False.elim (hd_absurd hd_filt)
  rw [hcollapse]
  have hmu_sq : (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius d : ℝ) = 1 :=
    mc_moebius_sq_real hd_sq
  calc (ArithmeticFunction.moebius d : ℝ) / normDensity D d *
        (lam d * normDensity D d * (ArithmeticFunction.moebius d : ℝ))
      = lam d *
          ((ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius d : ℝ)) *
          (normDensity D d / normDensity D d) := by ring
    _ = lam d := by rw [hmu_sq, div_self hg_ne, mul_one, mul_one]

/-- Pointwise function-level left inverse: if `lam` vanishes outside `selbergSupport P z`, then
`selbergWeightFromCoord P D z (selbergMobiusCoord P D z lam) = lam` everywhere on `ℕ`. -/
theorem selbergWeightFromCoord_mobiusCoord_of_support
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) {lam : ℕ → ℝ}
    (hsupp : ∀ d, d ∉ selbergSupport P z → lam d = 0) :
    selbergWeightFromCoord P D z (selbergMobiusCoord P D z lam) = lam := by
  ext d
  by_cases hd : d ∈ selbergSupport P z
  · exact selbergWeightFromCoord_mobiusCoord P D z lam hd
  · rw [selbergWeightFromCoord_of_notMem P D z _ hd, hsupp d hd]

/-- Right Möbius inversion (`y ↦ λ ↦ y`): for every `r ∈ selbergSupport P z` and any coordinate
function `y : ℕ → ℝ`, applying `selbergMobiusCoord` to `selbergWeightFromCoord P D z y` recovers
`y r` identically (Friedlander–Iwaniec, *Opera de Cribro*, Eqs. (7.7)–(7.8)). -/
theorem selbergMobiusCoord_weightFromCoord
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (y : ℕ → ℝ) {r : ℕ}
    (hr : r ∈ selbergSupport P z) :
    selbergMobiusCoord P D z (selbergWeightFromCoord P D z y) r = y r := by
  rw [mc_selbergMobiusCoord_def]
  have hr_mem := hr
  rw [mem_selbergSupport_iff] at hr_mem
  have hr_sq : Squarefree r := hr_mem.2.1
  have hrP : r ∣ P := hr_mem.2.2
  have hh_ne : recipExcess D r ≠ 0 := (recipExcess_pos D hr_sq hrP).ne'
  have hinner :
      ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d),
        selbergWeightFromCoord P D z y d * normDensity D d =
      ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ k ∈ (selbergSupport P z).filter (fun k ↦ d ∣ k), y k / recipExcess D k := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter] at hd
    have hd_mem := hd.1
    rw [mem_selbergSupport_iff] at hd_mem
    have hg_ne : normDensity D d ≠ 0 := (normDensity_pos D hd_mem.2.1 hd_mem.2.2).ne'
    rw [selbergWeightFromCoord_of_mem P D z y hd.1]
    field_simp [hg_ne]
  rw [hinner, sum_divisors_mul_sum_multiples_support]
  have hcollapse :
      ∑ k ∈ (selbergSupport P z).filter (fun k ↦ r ∣ k),
        y k / recipExcess D k *
          ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d ∧ d ∣ k),
            (ArithmeticFunction.moebius d : ℝ) =
      y r / recipExcess D r * (ArithmeticFunction.moebius r : ℝ) := by
    have hr_filt : r ∈ (selbergSupport P z).filter (fun k ↦ r ∣ k) :=
      Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩
    rw [Finset.sum_eq_single r]
    · rw [sum_moebius_support_interval hr hr dvd_rfl, ite_eq_left rfl]
    · intro k hk hkr
      rw [Finset.mem_filter] at hk
      rw [sum_moebius_support_interval hr hk.1 hk.2, ite_eq_right hkr, mul_zero]
    · intro hr_absurd
      exact False.elim (hr_absurd hr_filt)
  rw [hcollapse]
  have hmu_sq : (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius r : ℝ) = 1 :=
    mc_moebius_sq_real hr_sq
  calc (ArithmeticFunction.moebius r : ℝ) * recipExcess D r *
        (y r / recipExcess D r * (ArithmeticFunction.moebius r : ℝ))
      = y r *
          ((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius r : ℝ)) *
          (recipExcess D r / recipExcess D r) := by ring
    _ = y r := by rw [hmu_sq, div_self hh_ne, mul_one, mul_one]

/-- Linear constraint identity: for `1 ≤ z`, the weighted coordinate sum
`∑_{r ∈ selbergSupport P z} y_r(λ) / h(r)` equals `λ_1` for every `lam : ℕ → ℝ`
(Friedlander–Iwaniec, *Opera de Cribro*, Eq. (7.9)). -/
theorem sum_mobiusCoord_div_recipExcess_eq_lam_one
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) (lam : ℕ → ℝ) :
    ∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r = lam 1 := by
  rw [← selbergWeightFromCoord_one P D hz (selbergMobiusCoord P D z lam)]
  exact selbergWeightFromCoord_mobiusCoord P D z lam (one_mem_selbergSupport P hz)

/-- Normalization equivalence (`1 ≤ z`): the sieve normalization `λ_1 = 1` holds if and only if
the Möbius coordinates satisfy the linear constraint
`∑_{r ∈ selbergSupport P z} y_r(λ) / h(r) = 1` (Friedlander–Iwaniec, *Opera de Cribro*,
Eq. (7.9)). -/
theorem lam_one_eq_one_iff_sum_mobiusCoord
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) (lam : ℕ → ℝ) :
    lam 1 = 1 ↔
      ∑ r ∈ selbergSupport P z, selbergMobiusCoord P D z lam r / recipExcess D r = 1 := by
  rw [sum_mobiusCoord_div_recipExcess_eq_lam_one P D hz lam]

/-! ### 4. Concrete Numerical Evaluations at `P = 6` and Degeneracy Sharpness -/

private lemma mc_squarefree_six : Squarefree (6 : ℕ) := by
  have hcop : Nat.Coprime 2 3 := by decide
  exact (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private lemma mc_recipExcess_six_vals :
    recipExcess (reciprocalSieveDensity 6) 1 = 1 ∧
      recipExcess (reciprocalSieveDensity 6) 2 = 1 ∧
      recipExcess (reciprocalSieveDensity 6) 3 = 2 ∧
      recipExcess (reciprocalSieveDensity 6) 6 = 2 := by
  have htot :
      Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧ Nat.totient 3 = 2 ∧ Nat.totient 6 = 2 := by
    decide
  rw [recipExcess_reciprocalSieveDensity 6 squarefree_one,
    recipExcess_reciprocalSieveDensity 6 Nat.prime_two.squarefree,
    recipExcess_reciprocalSieveDensity 6 Nat.prime_three.squarefree,
    recipExcess_reciprocalSieveDensity 6 mc_squarefree_six,
    htot.1, htot.2.1, htot.2.2.1, htot.2.2.2]
  norm_num

/-- Explicit support evaluation at `P = 6, z = 6`:
`selbergSupport 6 6 = {1, 2, 3, 6}`. -/
theorem selbergSupport_six_six :
    selbergSupport 6 6 = ({1, 2, 3, 6} : Finset ℕ) := by
  rw [mc_selbergSupport_def]
  have hfloor : ⌊(6 : ℝ)⌋₊ = 6 := by
    exact_mod_cast Nat.floor_natCast (6 : ℕ)
  have hfilt :
      (Finset.Icc 1 6).filter (fun d ↦ Squarefree d ∧ d ∣ 6) =
        (Finset.Icc 1 6).filter (fun d ↦ d ∣ 6) := by
    apply Finset.filter_congr
    intro d _
    exact ⟨And.right, fun hd6 ↦ ⟨mc_squarefree_six.squarefree_of_dvd hd6, hd6⟩⟩
  rw [hfloor, hfilt]
  decide

/-- Explicit closed-form evaluation of `selbergSumG` at `P = 6, z = 6` on
`reciprocalSieveDensity 6`:
`G(6, D, 6) = 1 / φ(1) + 1 / φ(2) + 1 / φ(3) + 1 / φ(6) = 1 + 1 + 1/2 + 1/2 = 3`. -/
theorem selbergSumG_reciprocalSieveDensity_six :
    selbergSumG 6 (reciprocalSieveDensity 6) 6 = 3 := by
  rw [mc_selbergSumG_def, selbergSupport_six_six]
  obtain ⟨hh1, hh2, hh3, hh6⟩ := mc_recipExcess_six_vals
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
    Finset.sum_singleton, hh1, hh2, hh3, hh6]
  norm_num

/-- Explicit inverse-Möbius weight evaluation at `P = 6, z = 6` on `reciprocalSieveDensity 6` with
optimal constant coordinate `y ≡ 1 / 3`: the reconstructed weights coincide with the exact
Eratosthenes–Legendre Möbius weights `(λ_1, λ_2, λ_3, λ_6) = (1, -1, -1, 1)`. -/
theorem selbergWeightFromCoord_reciprocalSieveDensity_six :
    let y : ℕ → ℝ := fun _ ↦ (1 / 3 : ℝ)
    selbergWeightFromCoord 6 (reciprocalSieveDensity 6) 6 y 1 = 1 ∧
      selbergWeightFromCoord 6 (reciprocalSieveDensity 6) 6 y 2 = -1 ∧
      selbergWeightFromCoord 6 (reciprocalSieveDensity 6) 6 y 3 = -1 ∧
      selbergWeightFromCoord 6 (reciprocalSieveDensity 6) 6 y 6 = 1 := by
  intro y
  obtain ⟨hh1, hh2, hh3, hh6⟩ := mc_recipExcess_six_vals
  have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hmu3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hmu6 : ArithmeticFunction.moebius 6 = 1 := by
    have hcop23 : Nat.Coprime 2 3 := by decide
    have hm6 :
        ArithmeticFunction.moebius (2 * 3) =
          ArithmeticFunction.moebius 2 * ArithmeticFunction.moebius 3 :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop23
    simpa [hmu2, hmu3] using hm6
  have hf2 : (selbergSupport 6 6).filter (fun r ↦ 2 ∣ r) = ({2, 6} : Finset ℕ) := by
    rw [selbergSupport_six_six]
    decide
  have hf3 : (selbergSupport 6 6).filter (fun r ↦ 3 ∣ r) = ({3, 6} : Finset ℕ) := by
    rw [selbergSupport_six_six]
    decide
  have hf6 : (selbergSupport 6 6).filter (fun r ↦ 6 ∣ r) = ({6} : Finset ℕ) := by
    rw [selbergSupport_six_six]
    decide
  have hm2 : 2 ∈ selbergSupport 6 6 := by
    rw [selbergSupport_six_six]
    decide
  have hm3 : 3 ∈ selbergSupport 6 6 := by
    rw [selbergSupport_six_six]
    decide
  have hm6 : 6 ∈ selbergSupport 6 6 := by
    rw [selbergSupport_six_six]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [selbergWeightFromCoord_one 6 (reciprocalSieveDensity 6) (by norm_num : (1 : ℝ) ≤ 6) y]
    rw [selbergSupport_six_six]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton, hh1, hh2, hh3, hh6, y]
    norm_num
  · rw [selbergWeightFromCoord_of_mem 6 (reciprocalSieveDensity 6) 6 y hm2, hf2]
    rw [hmu2, mc_normDensity_def, reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton, hh2, hh6, y]
    norm_num
  · rw [selbergWeightFromCoord_of_mem 6 (reciprocalSieveDensity 6) 6 y hm3, hf3]
    rw [hmu3, mc_normDensity_def, reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
    simp only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton, hh3, hh6, y]
    norm_num
  · rw [selbergWeightFromCoord_of_mem 6 (reciprocalSieveDensity 6) 6 y hm6, hf6]
    rw [hmu6, mc_normDensity_def, reciprocalSieveDensity_apply, reciprocalSieveDensity_apply]
    simp only [Finset.sum_singleton, hh6, y]
    norm_num

/-- Truncated numerical evaluation at `P = 6, z = 3` on `reciprocalSieveDensity 6`:
`selbergSupport 6 3 = {1, 2, 3}` and `G(6, D, 3) = 1 + 1 + 1 / 2 = 5 / 2`. -/
theorem selbergSumG_reciprocalSieveDensity_six_three :
    selbergSupport 6 3 = ({1, 2, 3} : Finset ℕ) ∧
      selbergSumG 6 (reciprocalSieveDensity 6) 3 = 5 / 2 := by
  have hsupp : selbergSupport 6 3 = ({1, 2, 3} : Finset ℕ) := by
    rw [mc_selbergSupport_def]
    have hfloor : ⌊(3 : ℝ)⌋₊ = 3 := by
      exact_mod_cast Nat.floor_natCast (3 : ℕ)
    have hfilt :
        (Finset.Icc 1 3).filter (fun d ↦ Squarefree d ∧ d ∣ 6) =
          (Finset.Icc 1 3).filter (fun d ↦ d ∣ 6) := by
      apply Finset.filter_congr
      intro d _
      exact ⟨And.right, fun hd6 ↦ ⟨mc_squarefree_six.squarefree_of_dvd hd6, hd6⟩⟩
    rw [hfloor, hfilt]
    decide
  refine ⟨hsupp, ?_⟩
  rw [mc_selbergSumG_def, hsupp]
  obtain ⟨hh1, hh2, hh3, _⟩ := mc_recipExcess_six_vals
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, hh1, hh2, hh3]
  norm_num

/-- Sharpness of the strict prime-density condition `g(p) < g(1)` (part 1): if a raw density
candidate `g : ℕ → ℝ` satisfies `g(p) = g(1)` at a prime `p`, then the local reciprocal-excess
factor `(g(1) - g(p)) / g(p)` vanishes, forcing `h_g(r) = ∏_{q ∈ r.primeFactors} ((g(1) - g(q)) /
g(q))` to vanish on every nonzero multiple `r` of `p` (in particular at `r = p`, making
`1 / h_g(p)` singular). -/
theorem degeneratePrime_recipExcess_eq_zero
    (g : ℕ → ℝ) {p r : ℕ} (hp : p.Prime) (hgp : g p = g 1) (hpr : p ∣ r) (hr : r ≠ 0) :
    (g 1 - g p) / g p = 0 ∧
      (∏ q ∈ r.primeFactors, (g 1 - g q) / g q) = 0 := by
  have hfac : (g 1 - g p) / g p = 0 := by
    rw [hgp, sub_self, zero_div]
  refine ⟨hfac, ?_⟩
  have hp_mem : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpr, hr⟩
  exact Finset.prod_eq_zero hp_mem hfac

/-- Sharpness of the strict prime-density condition `g(p) < g(1)` (part 2): if
`p ∈ selbergSupport P z` is prime and a raw density candidate `g : ℕ → ℝ` with `g(1) ≠ 0`
satisfies `g(p) = g(1)`, then the nonzero weight vector `λ = δ_1 - δ_p` is supported on
`selbergSupport P z`, satisfies `λ(1) = 1`, and lies in the kernel of the raw Möbius coordinate
transform at every `r : ℕ`, breaking the invertible `λ ↔ y` diagonalization correspondence. -/
theorem degeneratePrime_mobiusCoord_kernel
    {P : ℕ} {z : ℝ} (g : ℕ → ℝ) (hg1 : g 1 ≠ 0) {p : ℕ}
    (hp : p.Prime) (hp_mem : p ∈ selbergSupport P z) (hgp : g p = g 1) :
    ∃ lam : ℕ → ℝ,
      (∀ d, d ∉ selbergSupport P z → lam d = 0) ∧
      lam 1 = 1 ∧
      ∀ r : ℕ,
        (ArithmeticFunction.moebius r : ℝ) *
          (∏ q ∈ r.primeFactors, (g 1 - g q) / g q) *
          (∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d * (g d / g 1)) = 0 := by
  have hp_supp := hp_mem
  rw [mem_selbergSupport_iff] at hp_supp
  have hz_one : 1 ≤ z := by
    have hfloor_ge : 1 ≤ ⌊z⌋₊ := hp.one_le.trans hp_supp.1.2
    by_contra! hz_lt
    have hzero : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr hz_lt
    omega
  have h1_mem : 1 ∈ selbergSupport P z := one_mem_selbergSupport P hz_one
  have hp_ne_one : p ≠ 1 := hp.ne_one
  let lam : ℕ → ℝ := fun d ↦ if d = 1 then 1 else if d = p then -1 else 0
  refine ⟨lam, ?_, ?_, ?_⟩
  · intro d hd_notMem
    have hd1 : d ≠ 1 := fun h ↦ hd_notMem (h ▸ h1_mem)
    have hdp : d ≠ p := fun h ↦ hd_notMem (h ▸ hp_mem)
    simp only [lam, hd1, hdp, ↓reduceIte]
  · simp only [lam, ↓reduceIte]
  · intro r
    by_cases hr1 : r = 1
    · rw [hr1]
      have hsum_zero :
          ∑ d ∈ (selbergSupport P z).filter (fun d ↦ 1 ∣ d), lam d * (g d / g 1) = 0 := by
        have hpair_sub : ({1, p} : Finset ℕ) ⊆ (selbergSupport P z).filter (fun d ↦ 1 ∣ d) := by
          intro d hd_pair
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd_pair
          rcases hd_pair with hd_eq | hd_eq
          · rw [hd_eq]
            exact Finset.mem_filter.mpr ⟨h1_mem, one_dvd 1⟩
          · rw [hd_eq]
            exact Finset.mem_filter.mpr ⟨hp_mem, one_dvd p⟩
        rw [← Finset.sum_subset hpair_sub]
        · rw [Finset.sum_pair hp_ne_one.symm]
          simp only [lam, ↓reduceIte, hp_ne_one, hgp, div_self hg1]
          ring
        · intro d _ hd_not_pair
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not_pair
          simp only [lam, hd_not_pair.1, hd_not_pair.2, ↓reduceIte, zero_mul]
      rw [hsum_zero, mul_zero]
    · by_cases hrp : r = p
      · rw [hrp]
        have hprod_zero : (∏ q ∈ p.primeFactors, (g 1 - g q) / g q) = 0 :=
          (degeneratePrime_recipExcess_eq_zero g hp hgp dvd_rfl hp.ne_zero).2
        rw [hprod_zero, mul_zero, zero_mul]
      · have hsum_zero :
            ∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d * (g d / g 1) = 0 := by
          apply Finset.sum_eq_zero
          intro d hd_filt
          rw [Finset.mem_filter] at hd_filt
          have hd1 : d ≠ 1 := by
            intro h_eq
            apply hr1
            exact Nat.dvd_one.mp (h_eq ▸ hd_filt.2)
          have hdp : d ≠ p := by
            intro h_eq
            rcases hp.eq_one_or_self_of_dvd r (h_eq ▸ hd_filt.2) with h1 | hp_eq
            · exact hr1 h1
            · exact hrp hp_eq
          simp only [lam, hd1, hdp, ↓reduceIte, zero_mul]
        rw [hsum_zero, mul_zero]

end PaperLib.NumberTheory.Sieve.ProgressionSieve
