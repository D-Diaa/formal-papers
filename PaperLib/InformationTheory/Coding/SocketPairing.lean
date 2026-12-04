/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import PaperLib.InformationTheory.Coding.SocketEnumerator

import Mathlib.Tactic.Positivity
import PaperLib.Probability.ConfigurationModel.Analytic
import PaperLib.Probability.ConfigurationModel.Basic

/-!
# Intra-Row Pair-Subset and Sequential Multi-Pool Socket-Pairing Bounds

This module develops two complementary non-asymptotic upper bounds for regular bipartite LDPC
socket ensembles:

1. **One-pool intra-row pair-subset and Stirling bounds**: odd-degree vanishing and the
   pair-subset upper bound `[X^{2r}] (evenCheckPoly k)^m ≤ \binom{m \binom{k}{2}}{r}`, its
   consequence for `socketOuterAvgWeight`, and a Stirling-factorial ratio estimate under balanced
   row-column socket counts `m * k = n * j`.
2. **Multi-pool sequential socket-pairing bounds**: the column-evenness subset family
   `multiPoolEvenPar`, odd-weight vanishing, sequential pairing-peeling bounds via
   `FixedPointFreeInvolution` and `pairingCount_eq_doubleFactorial`, `ρ`-parameterized bounds,
   and bridges to `socketUniformProb` over `BipartiteSocketConfig` (`ι`-indexed, three-, two-,
   and one-pool cases).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `InformationTheory.multiPoolEvenPar`: multi-pool active-socket tuples with prescribed pool
  weights and even total active-socket count at every column.

## Main results

* `InformationTheory.coeff_evenCheckPoly_pow_eq_zero_of_odd`,
  `InformationTheory.coeff_evenCheckPoly_pow_le_choose_mul_choose_two`: odd-degree vanishing and
  intra-row pair-subset upper bound for `(evenCheckPoly k)^m`.
* `InformationTheory.socketOuterAvgWeight_eq_zero_of_odd`,
  `InformationTheory.socketOuterAvgWeight_le_choose_mul_choose_div`,
  `InformationTheory.choose_mul_choose_two_div_choose_two_mul_le`: outer regular bipartite socket
  average weight enumerator bounds and Stirling-factorial ratio estimate.
* `InformationTheory.multiPoolEvenPar_def`, `InformationTheory.mem_multiPoolEvenPar`,
  `InformationTheory.multiPoolEvenPar_eq_empty_of_odd`: defining characterization and odd-weight
  emptiness of `multiPoolEvenPar`.
* `InformationTheory.card_multiPoolEvenPar_div_le`,
  `InformationTheory.card_multiPoolEvenPar_div_le_rho`: sequential peeling and `ρ`-parameterized
  upper bounds on `multiPoolEvenPar`.
* `InformationTheory.socketUniformProb_pi_add_eq_zero_eq`,
  `InformationTheory.socketUniformProb_pi_add_eq_zero_eq_zero_of_odd`,
  `InformationTheory.socketUniformProb_pi_add_eq_zero_le_pairing`,
  `InformationTheory.socketUniformProb_threePool_add_eq_zero_le_pairing`,
  `InformationTheory.socketUniformProb_twoPool_add_eq_zero_le_pairing`,
  `InformationTheory.socketUniformProb_onePool_transpose_eq_zero_le_pairing`: exact bridges to
  `socketUniformProb` and sequential pairing upper bounds in the general, three-, two-, and
  one-pool ensembles.
* `InformationTheory.exists_socketPairing_fin4_witness`: concrete non-vacuity witness on `Fin 4`.

## References

* T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge University Press, Cambridge,
  2008, Sections 3.3–3.4, `doi:10.1017/cbo9780511791338`, ISBN 978-0-521-85229-6, Zbl 1188.94001.
* J.-P. Tillich and G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength*, IEEE Transactions on Information Theory
  **60** (2014), no. 2, 1193–1202, `doi:10.1109/tit.2013.2292061`, `arXiv:0903.0566`.

## Tags

LDPC ensemble, socket pairing, weight enumerator, check-parity polynomial, sequential peeling
-/

public section

open scoped BigOperators Matrix Nat

namespace InformationTheory

/-! ### 1. One-Pool Intra-Row Pair-Subset and Stirling Bounds -/

section OnePool

/-- Every odd-degree coefficient of `(evenCheckPoly k)^m` vanishes. -/
theorem coeff_evenCheckPoly_pow_eq_zero_of_odd {k m M : ℕ} (hM : Odd M) :
    (evenCheckPoly k ^ m).coeff M = 0 := by
  induction m generalizing M with
  | zero =>
    have hM0 : M ≠ 0 := by rintro rfl; exact absurd hM (by decide)
    simp [Polynomial.coeff_one, hM0]
  | succ m ih =>
    rw [pow_succ, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = M := Finset.mem_antidiagonal.mp hx
    by_cases h1 : Odd x.1
    · rw [ih h1, zero_mul]
    · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp h1; obtain ⟨b, hb⟩ := hM
      have h2 : Odd x.2 := ⟨b - a, by omega⟩
      rw [coeff_evenCheckPoly,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h2), mul_zero]

private lemma evenCheckPoly_eq_sum (k : ℕ) :
    evenCheckPoly k = ∑ D : Finset (Fin k),
      if Even D.card then (Polynomial.X : Polynomial ℝ) ^ D.card else 0 := by
  ext c; rw [coeff_evenCheckPoly, Polynomial.finsetSum_coeff]
  have hite : ∀ (q : Prop) [Decidable q] (d : ℕ),
      (if q then (Polynomial.X : Polynomial ℝ) ^ d else 0).coeff c =
        if q ∧ c = d then 1 else 0 := fun q _ d ↦ by
    by_cases hq : q <;> simp [hq, Polynomial.coeff_X_pow]
  simp_rw [hite, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun D : Finset (Fin k) ↦ Even D.card ∧ c = D.card) =
      if Even c then Finset.powersetCard c (Finset.univ : Finset (Fin k)) else ∅ := by
    ext D; split_ifs with hc
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ hc, h.symm⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      exact fun hD h ↦ hc (h ▸ hD)
  rw [hfilt]; split_ifs <;> simp

private def rowSlice {m k : ℕ} (A : Finset (Fin m × Fin k)) (ρ : Fin m) : Finset (Fin k) :=
  Finset.univ.filter fun a : Fin k ↦ (ρ, a) ∈ A

private lemma sum_card_rowSlice {m k : ℕ} (A : Finset (Fin m × Fin k)) :
    ∑ ρ : Fin m, (rowSlice A ρ).card = A.card := by
  have hA : A = Finset.univ.biUnion fun ρ : Fin m ↦ (rowSlice A ρ).image fun a ↦ (ρ, a) := by
    ext ⟨ρ, a⟩; simp [rowSlice]
  conv_rhs => rw [hA]
  rw [Finset.card_biUnion]
  · exact (Finset.sum_congr rfl fun ρ _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
  · intro ρ₁ _ ρ₂ _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ hne ?_
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hab⟩; exact (Prod.mk.inj hab).1.symm

private lemma coeff_evenCheckPoly_pow_eq_card_filter (k m M : ℕ) :
    (evenCheckPoly k ^ m).coeff M =
      (((Finset.powersetCard M (Finset.univ : Finset (Fin m × Fin k))).filter
        fun A ↦ ∀ ρ : Fin m, Even (rowSlice A ρ).card).card : ℝ) := by
  let eSlice : Finset (Fin m × Fin k) ≃ (Fin m → Finset (Fin k)) :=
    ⟨fun A ρ ↦ rowSlice A ρ, fun D ↦ Finset.univ.biUnion fun ρ ↦ (D ρ).image fun a ↦ (ρ, a),
     fun A ↦ by ext ⟨ρ, a⟩; simp [rowSlice], fun D ↦ by ext ρ a; simp [rowSlice]⟩
  have hpow : evenCheckPoly k ^ m = ∏ _ρ : Fin m, ∑ D : Finset (Fin k),
      if Even D.card then (Polynomial.X : Polynomial ℝ) ^ D.card else 0 := by
    rw [← evenCheckPoly_eq_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : ∀ D : Fin m → Finset (Fin k),
      (∏ ρ : Fin m, if Even (D ρ).card then (Polynomial.X : Polynomial ℝ) ^ (D ρ).card else 0) =
        if ∀ ρ : Fin m, Even (D ρ).card then
          Polynomial.X ^ (∑ ρ : Fin m, (D ρ).card) else 0 := fun D ↦ by
    split_ifs with h
    · rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun ρ _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (h ρ) hc
    · push Not at h; rcases h with ⟨ρ₀, hρ₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ ρ₀)
        (ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_even_iff_odd.mpr hρ₀))
  have hite : ∀ (q : Prop) [Decidable q] (d : ℕ),
      (if q then (Polynomial.X : Polynomial ℝ) ^ d else 0).coeff M =
        if q ∧ M = d then 1 else 0 := fun q _ d ↦ by
    by_cases hq : q <;> simp [hq, Polynomial.coeff_X_pow]
  rw [hpow, Fintype.prod_sum, Polynomial.finsetSum_coeff]; simp_rw [hprod, hite]
  rw [← eSlice.sum_comp (g := fun D ↦
    if (∀ ρ : Fin m, Even (D ρ).card) ∧ M = ∑ ρ : Fin m, (D ρ).card then (1 : ℝ) else 0)]
  simp only [eSlice, Equiv.coe_fn_mk, sum_card_rowSlice, Finset.sum_boole]
  congr 2; ext A; simp [Finset.mem_powersetCard, eq_comm, and_comm]

private def listPairs {k : ℕ} (l : List (Fin k)) : Finset (Finset (Fin k)) :=
  (Finset.univ : Finset (Fin (l.length / 2))).image fun i ↦
    ({l[2 * i.1]'(by omega), l[2 * i.1 + 1]'(by omega)} : Finset (Fin k))

private lemma card_listPairs {k : ℕ} {l : List (Fin k)} (hl : l.Nodup) :
    (listPairs l).card = l.length / 2 := by
  dsimp only [listPairs]; rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have hmem : l[2 * i.1]'(by omega) ∈
      ({l[2 * j.1]'(by omega), l[2 * j.1 + 1]'(by omega)} : Finset (Fin k)) := by
    have h0 : l[2 * i.1]'(by omega) ∈
        ({l[2 * i.1]'(by omega), l[2 * i.1 + 1]'(by omega)} : Finset (Fin k)) :=
      Finset.mem_insert_self _ _
    change l[2 * i.1]'(by omega) ∈ (fun t : Fin (l.length / 2) ↦
      ({l[2 * t.1]'(by omega), l[2 * t.1 + 1]'(by omega)} : Finset (Fin k))) j
    rwa [← hij]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h <;> have := (List.Nodup.getElem_inj_iff hl).mp h <;>
    exact Fin.ext (by omega)

private lemma mem_iff_mem_listPairs {k : ℕ} {l : List (Fin k)} (heven : Even l.length)
    (a : Fin k) : a ∈ l ↔ ∃ e ∈ listPairs l, a ∈ e := by
  constructor
  · intro ha; obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
    have h2 : l.length = 2 * (l.length / 2) := by rcases heven with ⟨q, hq⟩; omega
    refine ⟨{l[2 * (t / 2)]'(by omega), l[2 * (t / 2) + 1]'(by omega)},
      Finset.mem_image.mpr ⟨⟨t / 2, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one t with hm | hm
    · exact Finset.mem_insert.mpr (Or.inl (by congr 1; omega))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by congr 1; omega)))
  · rintro ⟨e, he, hae⟩
    simp only [listPairs, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨i, rfl⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hae
    rcases hae with rfl | rfl <;> exact List.getElem_mem _

/-- **Intra-row pair-subset upper bound**:
`[X^{2r}] (evenCheckPoly k)^m ≤ \binom{m \binom{k}{2}}{r}`. -/
theorem coeff_evenCheckPoly_pow_le_choose_mul_choose_two (k m r : ℕ) :
    (evenCheckPoly k ^ m).coeff (2 * r) ≤ (((m * k.choose 2).choose r : ℕ) : ℝ) := by
  rw [coeff_evenCheckPoly_pow_eq_card_filter]; norm_cast
  let U : Finset (Fin m × Finset (Fin k)) :=
    Finset.univ ×ˢ Finset.powersetCard 2 (Finset.univ : Finset (Fin k))
  let pairCover : Finset (Fin m × Fin k) → Finset (Fin m × Finset (Fin k)) :=
    fun A ↦ Finset.univ.biUnion fun ρ : Fin m ↦
      (listPairs ((rowSlice A ρ).sort (· ≤ ·))).image fun e ↦ (ρ, e)
  rw [show m * k.choose 2 = U.card by simp [U, Finset.card_product, Finset.card_powersetCard],
    ← Finset.card_powersetCard r U]
  refine Finset.card_le_card_of_injOn pairCover (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
  -- Step 1: `pairCover` maps each row-even `2r`-subset `A` to an `r`-subset of `U`.
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hA
    refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun ⟨ρ, e⟩ hm ↦ ?_, ?_⟩)
    · simp only [pairCover, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hm
      rcases hm with ⟨ρ', e', he', heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [listPairs, Finset.mem_image, Finset.mem_univ, true_and] at he'
      rcases he' with ⟨i, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair fun h ↦ by
          have := (List.Nodup.getElem_inj_iff ((rowSlice A ρ').sort_nodup _)).mp h; omega⟩⟩
    · dsimp only [pairCover]; rw [Finset.card_biUnion]
      · have hsum : ∑ ρ : Fin m, ((listPairs ((rowSlice A ρ).sort (· ≤ ·))).image
            fun e ↦ (ρ, e)).card = ∑ ρ : Fin m, (rowSlice A ρ).card / 2 :=
          Finset.sum_congr rfl fun ρ _ ↦ by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
              card_listPairs ((rowSlice A ρ).sort_nodup _), Finset.length_sort]
        have h2 : 2 * ∑ ρ : Fin m, (rowSlice A ρ).card / 2 = 2 * r := by
          rw [Finset.mul_sum, Finset.sum_congr rfl (fun ρ _ ↦
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (hA.2 ρ))), sum_card_rowSlice A, hA.1]
        rw [hsum]; omega
      · intro ρ₁ _ ρ₂ _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ hne ?_
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hab⟩; exact (Prod.mk.inj hab).1.symm
  -- Step 2: `A` is uniquely reconstructed as the union of its intra-row pairs.
  · ext ⟨ρ, a⟩
    have hiff : ∀ A, (∀ ρ', Even (rowSlice A ρ').card) →
        ((ρ, a) ∈ A ↔ ∃ e, (ρ, e) ∈ pairCover A ∧ a ∈ e) := fun A hA ↦ by
      rw [show (ρ, a) ∈ A ↔ a ∈ (rowSlice A ρ).sort (· ≤ ·) by simp [rowSlice, Finset.mem_sort],
        mem_iff_mem_listPairs (by simpa [Finset.length_sort] using hA ρ)]
      refine ⟨fun ⟨e, he, hae⟩ ↦ ⟨e, Finset.mem_biUnion.mpr ⟨ρ, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨e, he, rfl⟩⟩, hae⟩, fun ⟨e, he, hae⟩ ↦ ?_⟩
      simp only [pairCover, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      rcases he with ⟨ρ', e', he', hpair⟩; obtain ⟨hρ, rfl⟩ := Prod.mk.inj hpair
      exact ⟨e', hρ ▸ he', hae⟩
    rw [hiff A₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)).2,
      hiff A₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)).2, heq]

/-- Odd total active-socket count `Odd (j * s)` annihilates `socketOuterAvgWeight`. -/
theorem socketOuterAvgWeight_eq_zero_of_odd {m n k j s : ℕ} (h : Odd (j * s)) :
    socketOuterAvgWeight m n k j s = 0 := by
  rw [socketOuterAvgWeight_def, coeff_evenCheckPoly_pow_eq_zero_of_odd h, mul_zero, zero_div]

/-- Intra-row pair-subset upper bound for `socketOuterAvgWeight` when `Even (j * s)`. -/
theorem socketOuterAvgWeight_le_choose_mul_choose_div {m n k j s : ℕ} (h : Even (j * s)) :
    socketOuterAvgWeight m n k j s ≤
      (n.choose s : ℝ) * (((m * k.choose 2).choose (j * s / 2) : ℕ) : ℝ) /
        ((n * j).choose (j * s) : ℝ) := by
  rw [socketOuterAvgWeight_def]
  have hev : j * s = 2 * (j * s / 2) := by rcases h with ⟨t, ht⟩; omega
  have hle := coeff_evenCheckPoly_pow_le_choose_mul_choose_two k m (j * s / 2); rw [← hev] at hle
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- Stirling-factorial upper bound for `\binom{m \binom{k}{2}}{r} / \binom{n j}{2r}` under
`m * k = n * j` and `2r ≤ ρ n j` (`ρ < 1`). -/
theorem choose_mul_choose_two_div_choose_two_mul_le {m n k j r : ℕ} {ρ : ℝ}
    (_hj : 0 < j) (_hk : 1 ≤ k) (hbal : m * k = n * j)
    (hrho : ((2 * r : ℕ) : ℝ) ≤ ρ * ((n * j : ℕ) : ℝ)) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (((m * k.choose 2).choose r : ℕ) : ℝ) / ((n * j).choose (2 * r) : ℝ) ≤
      Real.sqrt 2 * ((((k - 1 : ℕ) : ℝ) * (2 * (r : ℝ)) /
        (Real.exp 1 * (1 - ρ) ^ 2 * ((n * j : ℕ) : ℝ))) ^ r) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, div_one, pow_zero, mul_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · set N : ℕ := n * j; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hN_pos : 0 < N := by
      by_contra hN0; rw [Nat.eq_zero_of_not_pos hN0, Nat.cast_zero, mul_zero] at hrho
      linarith [show (0 : ℝ) < ((2 * r : ℕ) : ℝ) by positivity]
    have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h2r_le_N : 2 * r ≤ N := by
      exact_mod_cast hrho.trans (mul_le_of_le_one_left hNR_pos.le hρ1.le)
    -- Step 1: Rewrite `m * k.choose 2` as `N * (k - 1) / 2` and bound numerator and denominator.
    have hmk_eq : ((m * k.choose 2 : ℕ) : ℝ) = (N : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
      have hcastN : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
      have hcast : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcastN
      have hbalR : (m : ℝ) * (k : ℝ) = (N : ℝ) := by exact_mod_cast hbal
      calc ((m * k.choose 2 : ℕ) : ℝ)
          = (m : ℝ) * (2 * (k.choose 2 : ℝ)) / 2 := by rw [Nat.cast_mul]; ring
        _ = (m : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / 2 := by rw [hcast]
        _ = (N : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by rw [← mul_assoc, hbalR]
    have hnum : (((m * k.choose 2).choose r : ℕ) : ℝ) ≤
        ((N : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) ^ r / (r ! : ℝ) := by
      simpa [hmk_eq] using Nat.choose_le_pow_div r (m * k.choose 2) (α := ℝ)
    have hsub_le : (1 - ρ) * (N : ℝ) ≤ ((N + 1 - 2 * r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.le_succ_of_le h2r_le_N), Nat.cast_succ]; linarith [hrho]
    have hden_pos : 0 < ((1 - ρ) * (N : ℝ)) ^ (2 * r) / (((2 * r)! : ℕ) : ℝ) := by positivity
    have hden : ((1 - ρ) * (N : ℝ)) ^ (2 * r) / (((2 * r)! : ℕ) : ℝ) ≤
        (N.choose (2 * r) : ℝ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsub_le (2 * r))
        (by positivity)).trans (Nat.pow_le_choose (2 * r) N (α := ℝ))
    -- Step 2: Combine with Stirling's `(2r)! / r! ≤ √2 * (4r / e)^r`.
    have hdiv_le : (((m * k.choose 2).choose r : ℕ) : ℝ) / (N.choose (2 * r) : ℝ) ≤
        (((N : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) ^ r / ((1 - ρ) * (N : ℝ)) ^ (2 * r)) *
          ((((2 * r)! : ℕ) : ℝ) / (r ! : ℝ)) :=
      (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq (by field_simp)
    calc (((m * k.choose 2).choose r : ℕ) : ℝ) / (N.choose (2 * r) : ℝ)
        ≤ (((N : ℝ) * ((k - 1 : ℕ) : ℝ) / 2) ^ r / ((1 - ρ) * (N : ℝ)) ^ (2 * r)) *
            (Real.sqrt 2 * (4 * (r : ℝ) / Real.exp 1) ^ r) :=
          hdiv_le.trans (mul_le_mul_of_nonneg_left
            (ProbabilityTheory.ConfigurationModel.factorial_two_mul_div_factorial_le hr0)
            (by positivity))
      _ = Real.sqrt 2 * ((((k - 1 : ℕ) : ℝ) * (2 * (r : ℝ)) /
            (Real.exp 1 * (1 - ρ) ^ 2 * (N : ℝ))) ^ r) := by
          rw [show ((1 - ρ) * (N : ℝ)) ^ (2 * r) = (((1 - ρ) * (N : ℝ)) ^ 2) ^ r by rw [pow_mul],
            ← div_pow, mul_left_comm, ← mul_pow]; congr 2
          have := hNR_pos.ne'; have := h1ρ.ne'; have := (Real.exp_pos 1).ne'; field_simp; ring

end OnePool

/-! ### 2. Multi-Pool Column-Evenness Family and Sequential Socket-Pairing Bounds -/

section MultiPool

open ProbabilityTheory.ConfigurationModel

/-- Multi-pool active-socket tuples `A : ∀ i : ι, Finset (C × Fin (j i))` with prescribed pool
weights `|(A i)| = M i` and even total active-socket count at every column `c : C`. -/
def multiPoolEvenPar {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    (j M : ι → ℕ) : Finset (∀ i : ι, Finset (C × Fin (j i))) :=
  (Fintype.piFinset fun i ↦ Finset.powersetCard (M i) Finset.univ).filter fun A ↦
    ∀ c : C, Even (∑ i : ι, (Finset.univ.filter fun b : Fin (j i) ↦ (c, b) ∈ A i).card)

/-- Explicit filter-of-piFinset formula for `multiPoolEvenPar`. -/
theorem multiPoolEvenPar_def {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    (j M : ι → ℕ) :
    multiPoolEvenPar (C := C) j M =
      (Fintype.piFinset fun i ↦ Finset.powersetCard (M i) Finset.univ).filter fun A ↦
        ∀ c : C, Even (∑ i : ι, (Finset.univ.filter fun b : Fin (j i) ↦ (c, b) ∈ A i).card) := by
  unfold multiPoolEvenPar; rfl

/-- Membership characterization for `multiPoolEvenPar`: prescribed pool cardinalities and even
total active-socket counts at every column. -/
@[simp]
theorem mem_multiPoolEvenPar {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    {j M : ι → ℕ} {A : ∀ i : ι, Finset (C × Fin (j i))} :
    A ∈ multiPoolEvenPar (C := C) j M ↔ (∀ i : ι, (A i).card = M i) ∧
      ∀ c : C, Even (∑ i : ι, (Finset.univ.filter fun b : Fin (j i) ↦ (c, b) ∈ A i).card) := by
  simp [multiPoolEvenPar_def, Fintype.mem_piFinset, Finset.mem_powersetCard]

private lemma card_finset_col_sum {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
    (S : Finset (C × Fin d)) :
    ∑ c : C, (Finset.univ.filter fun b : Fin d ↦ (c, b) ∈ S).card = S.card := by
  have hS : S = Finset.univ.biUnion
      fun c : C ↦ (Finset.univ.filter fun b : Fin d ↦ (c, b) ∈ S).image fun b ↦ (c, b) := by
    ext ⟨c, b⟩; simp
  conv_rhs => rw [hS]
  rw [Finset.card_biUnion]
  · exact (Finset.sum_congr rfl fun c _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
  · intro c₁ _ c₂ _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ hne ?_
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hbc⟩; exact (Prod.mk.inj hbc).1.symm

/-- If the total active-socket weight `∑ i, M i` is odd, `multiPoolEvenPar j M` is empty. -/
theorem multiPoolEvenPar_eq_empty_of_odd {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [DecidableEq C] {j M : ι → ℕ} (h : Odd (∑ i : ι, M i)) :
    multiPoolEvenPar (C := C) j M = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro A hA; rw [mem_multiPoolEvenPar] at hA
  have hev : Even (∑ i : ι, M i) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (hA.1 i).symm,
      Finset.sum_congr rfl fun i _ ↦ (card_finset_col_sum (A i)).symm, Finset.sum_comm]
    exact Finset.even_sum _ fun c _ ↦ hA.2 c
  exact Nat.not_even_iff_odd.mpr h hev

private noncomputable def validPairsForInv {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq C] {j : ι → ℕ} (U : ∀ i : ι, Finset (C × Fin (j i)))
    (β : ι → Type 0) [∀ i, Fintype (β i)]
    (π : FixedPointFreeInvolution (Σ i, β i)) : Finset (∀ i : ι, β i ↪ ↥(U i)) :=
  Finset.univ.filter fun f ↦ ∀ z : Σ i, β i, ((f z.1 z.2).1).1 = ((f (π z).1 (π z).2).1).1

private lemma sigma_emb_inj {ι : Type*} {β γ : ι → Type*} (f : ∀ i, β i ↪ γ i)
    {a b : Σ i, β i} (h : (⟨a.1, f a.1 a.2⟩ : Σ i, γ i) = ⟨b.1, f b.1 b.2⟩) : a = b := by
  rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; dsimp at h
  obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp h
  exact Sigma.ext rfl (heq_of_eq ((f i).injective (eq_of_heq h2)))

private lemma prod_descFactorial_update_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u b : ι → ℕ) (k : ι) (hu : 1 ≤ u k) (hb : 1 ≤ b k) :
    (∏ i : ι, ((u i).descFactorial (b i) : ℝ)) =
      (u k : ℝ) * ∏ i : ι, (((u i - if i = k then 1 else 0).descFactorial
        (b i - if i = k then 1 else 0)) : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ (((u i - if i = k then 1 else 0).descFactorial
      (b i - if i = k then 1 else 0)) : ℝ)) (Finset.mem_univ k), ite_eq_left rfl]
  have hdesc : (u k).descFactorial (b k) = u k * (u k - 1).descFactorial (b k - 1) := by
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le' hu
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hb
    rw [ha', hb', Nat.succ_descFactorial_succ]; simp
  rw [hdesc, Nat.cast_mul, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]

private lemma mem_update_erase {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] (S : ∀ i, Finset (α i)) (k : ι) (a : α k) (i : ι) (x : α i) :
    x ∈ Function.update S k ((S k).erase a) i ↔ x ∈ S i ∧ (⟨i, x⟩ : Σ l, α l) ≠ ⟨k, a⟩ := by
  by_cases hik : i = k <;> [subst hik; skip] <;>
    simp [*, Finset.mem_erase, and_comm, Sigma.ext_iff]

private lemma card_subtype_ne_pair {ι : Type*} [DecidableEq ι] {β : ι → Type 0}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (z₀ z₁ : Σ i, β i) (hne : z₁ ≠ z₀) (i : ι) :
    Fintype.card {x : β i // (⟨i, x⟩ : Σ k, β k) ≠ z₀ ∧ (⟨i, x⟩ : Σ k, β k) ≠ z₁} =
      Fintype.card (β i) - ((if i = z₀.1 then 1 else 0) + (if i = z₁.1 then 1 else 0)) := by
  classical
  let E₀ : Finset (β i) := Finset.univ.filter fun x ↦ (⟨i, x⟩ : Σ k, β k) = z₀
  let E₁ : Finset (β i) := Finset.univ.filter fun x ↦ (⟨i, x⟩ : Σ k, β k) = z₁
  have hcard_eq : ∀ z : Σ k, β k,
      (Finset.univ.filter fun x : β i ↦ (⟨i, x⟩ : Σ k, β k) = z).card =
        if i = z.1 then 1 else 0 := by
    rintro ⟨k, y⟩; by_cases hik : i = k
    · subst hik; simp [Finset.filter_eq']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro x _ heq; exact hik (congrArg Sigma.fst heq)
  have hdisj : Disjoint E₀ E₁ := Finset.disjoint_left.mpr fun x h0 h1 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h0).2)
  have hsub : {x : β i // (⟨i, x⟩ : Σ k, β k) ≠ z₀ ∧ (⟨i, x⟩ : Σ k, β k) ≠ z₁} ≃
      ↥((E₀ ∪ E₁)ᶜ) :=
    ⟨fun ⟨x, h0, h1⟩ ↦ ⟨x, by simp [E₀, E₁, h0, h1]⟩,
     fun ⟨x, hx⟩ ↦ ⟨x, by simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
       Finset.mem_univ, true_and, not_or, E₀, E₁] at hx; exact hx⟩,
     fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr hsub, Fintype.card_coe, Finset.card_compl,
    Finset.card_union_of_disjoint hdisj, hcard_eq z₀, hcard_eq z₁]

private lemma card_validPairsForInv_le {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [DecidableEq C] {j M : ι → ℕ} {C_bnd : ℝ} (hC0 : 0 ≤ C_bnd)
    (hbnd : ∀ i, M i ≠ 0 →
      (j i : ℝ) / ((Fintype.card C * j i - M i + 1 : ℕ) : ℝ) ≤ C_bnd) :
    ∀ (r : ℕ) (U : ∀ i : ι, Finset (C × Fin (j i)))
      (β : ι → Type 0) [∀ i, Fintype (β i)]
      (π : FixedPointFreeInvolution (Σ i, β i)),
      (∑ i : ι, Fintype.card (β i) = 2 * r) →
      (∀ i, Fintype.card (β i) ≤ (U i).card) → (∀ i, Fintype.card (β i) ≤ M i) →
      (∀ i, (U i).card - Fintype.card (β i) = Fintype.card C * j i - M i) →
      ((validPairsForInv U β π).card : ℝ) ≤
        C_bnd ^ r * ∏ i : ι, ((U i).card.descFactorial (Fintype.card (β i)) : ℝ)
  | 0, U, β, _, π, hsum, _, _, _ => by
    have hzero : ∀ i : ι, Fintype.card (β i) = 0 := fun i ↦ by
      have := Finset.single_le_sum (f := fun k ↦ Fintype.card (β k)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i); omega
    have hsub : Subsingleton (∀ i : ι, β i ↪ ↥(U i)) :=
      ⟨fun f g ↦ funext fun i ↦ DFunLike.ext _ _ fun x ↦
        (Fintype.card_eq_zero_iff.mp (hzero i)).elim x⟩
    rw [pow_zero, one_mul, Finset.prod_eq_one fun i _ ↦ by
      rw [hzero i, Nat.descFactorial_zero, Nat.cast_one]]
    exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.mpr hsub)
  | r + 1, U, β, _, π, hsum, hcard_le, hβ_le, hinv => by
    classical
    -- Step 1: Peel an arbitrary matched pair `(z₀, z₁ = π z₀)` and restrict `π` to `β'`.
    obtain ⟨z₀⟩ := Fintype.card_pos_iff.mp (by rw [Fintype.card_sigma, hsum]; omega :
      0 < Fintype.card (Σ i : ι, β i))
    let z₁ : Σ i, β i := π z₀
    have hzne : z₁ ≠ z₀ := π.apply_ne_self z₀
    let β' : ι → Type 0 :=
      fun i ↦ {x : β i // (⟨i, x⟩ : Σ k, β k) ≠ z₀ ∧ (⟨i, x⟩ : Σ k, β k) ≠ z₁}
    let eSum : (Σ i : ι, β' i) ≃ {z : Σ i, β i // z ≠ z₀ ∧ z ≠ z₁} :=
      ⟨fun ⟨i, ⟨x, h0, h1⟩⟩ ↦ ⟨⟨i, x⟩, h0, h1⟩, fun ⟨⟨i, x⟩, h0, h1⟩ ↦ ⟨i, ⟨x, h0, h1⟩⟩,
       fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl⟩
    let τ : FixedPointFreeInvolution {z : Σ i, β i // z ≠ z₀ ∧ z ≠ z₁} :=
      FixedPointFreeInvolution.ofFun
        (fun x ↦ ⟨π x.1, ⟨fun h ↦ x.2.2 (π.apply_eq_iff.mp h).symm,
          fun h ↦ x.2.1 (π.injective h)⟩⟩)
        (fun x ↦ Subtype.ext (π.apply_apply x.1))
        (fun x h ↦ π.apply_ne_self x.1 (congrArg Subtype.val h))
    let π' : FixedPointFreeInvolution (Σ i, β' i) :=
      FixedPointFreeInvolution.ofFun (fun w ↦ eSum.symm (τ (eSum w)))
        (fun w ↦ by simp [τ.apply_apply])
        (fun w hw ↦ τ.apply_ne_self (eSum w) (eSum.symm.injective (by simpa using hw)))
    have hπ'_fst : ∀ w : Σ i, β' i,
        (⟨(π' w).1, (π' w).2.1⟩ : Σ k, β k) = π ⟨w.1, w.2.1⟩ := by
      rintro ⟨i, x, h0, h1⟩
      dsimp only [π', τ, eSum]
      rw [FixedPointFreeInvolution.ofFun_apply, FixedPointFreeInvolution.ofFun_apply]
      exact Sigma.eta _
    -- Step 2: Track residual pools `U' u₀ u₁`, cardinalities, and the inductive step bound.
    let T₁ := ↥(U z₀.1)
    let T₂ (u₀ : T₁) := {u : ↥(U z₁.1) //
      u.1.1 = u₀.1.1 ∧ (⟨z₁.1, u.1⟩ : Σ k, C × Fin (j k)) ≠ ⟨z₀.1, u₀.1⟩}
    let U₁ (u₀ : T₁) := Function.update U z₀.1 ((U z₀.1).erase u₀.1)
    let U' (u₀ : T₁) (u₁ : T₂ u₀) := Function.update (U₁ u₀) z₁.1 (((U₁ u₀) z₁.1).erase u₁.1.1)
    let b₁ : ι → ℕ := fun i ↦ Fintype.card (β i) - if i = z₀.1 then 1 else 0
    let u₁c : ι → ℕ := fun i ↦ (U i).card - if i = z₀.1 then 1 else 0
    have hβ'card : ∀ i, Fintype.card (β' i) = b₁ i - if i = z₁.1 then 1 else 0 := fun i ↦ by
      rw [card_subtype_ne_pair z₀ z₁ hzne i, Nat.sub_add_eq]
    have hU'card : ∀ u₀ u₁ i, (U' u₀ u₁ i).card = u₁c i - if i = z₁.1 then 1 else 0 :=
      fun u₀ u₁ i ↦ by
        have h1 : ∀ k, (U₁ u₀ k).card = u₁c k := fun k ↦ by
          by_cases hk : k = z₀.1 <;> [subst hk; skip]
          · simp [U₁, u₁c, Finset.card_erase_of_mem u₀.2]
          · simp [U₁, u₁c, hk]
        have hu1 : u₁.1.1 ∈ U₁ u₀ z₁.1 :=
          (mem_update_erase U z₀.1 u₀.1 z₁.1 u₁.1.1).mpr ⟨u₁.1.2, u₁.2.2⟩
        by_cases hi : i = z₁.1 <;> [subst hi; skip]
        · simp [U', Finset.card_erase_of_mem hu1, h1]
        · simp [U', hi, h1]
    have hsum' : ∑ i : ι, Fintype.card (β' i) = 2 * r := by
      have hsub : Fintype.card (Σ i : ι, β' i) = Fintype.card (Σ i : ι, β i) - 2 := by
        rw [Fintype.card_congr eSum]; exact FixedPointFreeInvolution.card_compl_pair z₀ ⟨z₁, hzne⟩
      rw [Fintype.card_sigma, Fintype.card_sigma, hsum] at hsub; omega
    have h1β₁ : 1 ≤ Fintype.card (β z₀.1) := Fintype.card_pos_iff.mpr ⟨z₀.2⟩
    have hd_le : ∀ i, (if i = z₀.1 then 1 else 0) + (if i = z₁.1 then 1 else 0) ≤
        Fintype.card (β i) := fun i ↦ by
      rcases h0' : z₀ with ⟨k₀, y₀⟩; rcases h1' : z₁ with ⟨k₁, y₁⟩
      by_cases h0 : i = k₀ <;> by_cases h1 : i = k₁
      · subst h0 h1; simp only [↓reduceIte]
        exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr
          ⟨y₀, y₁, fun heq ↦ hzne (by simp [h0', h1', heq])⟩)
      · subst h0; simp only [h1, ↓reduceIte, add_zero]; exact Fintype.card_pos_iff.mpr ⟨y₀⟩
      · subst h1; simp only [h0, ↓reduceIte, zero_add]; exact Fintype.card_pos_iff.mpr ⟨y₁⟩
      · simp [h0, h1]
    have h1b₁₂ : 1 ≤ b₁ z₁.1 := by
      have := hd_le z₁.1; simp only [↓reduceIte] at this; dsimp only [b₁]; split_ifs at * <;> omega
    have hb₁_le_u₁ : ∀ i, b₁ i ≤ u₁c i := fun i ↦ by
      have := hcard_le i; dsimp only [b₁, u₁c]; split_ifs <;> omega
    let C_step : ℝ := C_bnd ^ r * ∏ i : ι,
      (((u₁c i - if i = z₁.1 then 1 else 0).descFactorial
        (b₁ i - if i = z₁.1 then 1 else 0)) : ℝ)
    have hstep_bnd : ∀ (u₀ : T₁) (u₁ : T₂ u₀),
        ((validPairsForInv (U' u₀ u₁) β' π').card : ℝ) ≤ C_step := fun u₀ u₁ ↦ by
      have hrec := card_validPairsForInv_le hC0 hbnd r (U' u₀ u₁) β' π' hsum'
        (fun i ↦ by rw [hβ'card, hU'card]; have := hb₁_le_u₁ i; omega)
        (fun i ↦ by rw [hβ'card]; have := hβ_le i; dsimp only [b₁]; omega)
        (fun i ↦ by
          rw [hβ'card, hU'card, ← hinv i]; have := hd_le i; have := hcard_le i
          dsimp only [b₁, u₁c]; omega)
      refine hrec.trans_eq ?_; congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hU'card, hβ'card]
    -- Step 3: Fiberwise decomposition by `(u₀, u₁) = (f z₀, f z₁)` injects into `U' u₀ u₁`.
    let embVal (f : ∀ i : ι, β i ↪ ↥(U i)) : ∀ i : ι, β i ↪ C × Fin (j i) :=
      fun i ↦ (f i).trans ⟨Subtype.val, Subtype.val_injective⟩
    let pickPair (f : ↥(validPairsForInv U β π)) : Σ u₀ : T₁, T₂ u₀ :=
      ⟨f.1 z₀.1 z₀.2, ⟨f.1 z₁.1 z₁.2, ((Finset.mem_filter.mp f.2).2 z₀).symm,
        fun heq ↦ hzne (sigma_emb_inj (embVal f.1) heq)⟩⟩
    have hfib_le : ∀ p : Σ u₀ : T₁, T₂ u₀,
        ((Finset.univ : Finset ↥(validPairsForInv U β π)).filter fun f ↦ pickPair f = p).card ≤
          (validPairsForInv (U' p.1 p.2) β' π').card := fun ⟨u₀, u₁⟩ ↦ by
      rw [← Fintype.card_coe, ← Fintype.card_coe (validPairsForInv (U' u₀ u₁) β' π')]
      have hget : ∀ {a b : T₁} {x : T₂ a} {y : T₂ b}, (⟨a, x⟩ : Σ c, T₂ c) = ⟨b, y⟩ →
          x.1.1 = y.1.1 := fun h ↦ by
        obtain ⟨rfl, hxy⟩ := Sigma.ext_iff.mp h
        exact congrArg (fun u : T₂ _ ↦ u.1.1) (eq_of_heq hxy)
      refine Fintype.card_le_of_injective (fun ⟨⟨f, hf⟩, hp⟩ ↦
        have hpeq : pickPair ⟨f, hf⟩ = ⟨u₀, u₁⟩ := (Finset.mem_filter.mp hp).2
        have h1eq : (f z₀.1 z₀.2).1 = u₀.1 := congrArg (fun s : Σ a : T₁, T₂ a ↦ s.1.1) hpeq
        have h2eq : (f z₁.1 z₁.2).1 = u₁.1.1 := hget hpeq
        ⟨fun i ↦
          { toFun := fun x ↦ ⟨(f i x.1).1, (mem_update_erase _ z₁.1 u₁.1.1 i _).mpr
              ⟨(mem_update_erase U z₀.1 u₀.1 i _).mpr ⟨(f i x.1).2, fun hs ↦ x.2.1 <|
                sigma_emb_inj (embVal f) (hs.trans (by dsimp [embVal]; rw [h1eq]))⟩,
               fun hs ↦ x.2.2 <|
                sigma_emb_inj (embVal f) (hs.trans (by dsimp [embVal]; rw [h2eq]))⟩⟩
            inj' := fun a b hab ↦ Subtype.ext ((f i).injective (Subtype.ext
              (congrArg (Subtype.val : ↥(U' u₀ u₁ i) → C × Fin (j i)) hab))) },
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w ↦
            ((Finset.mem_filter.mp hf).2 ⟨w.1, w.2.1⟩).trans
              (congrArg (fun z : Σ k, β k ↦ ((f z.1 z.2).1).1) (hπ'_fst w).symm)⟩⟩) ?_
      rintro ⟨⟨f₁, hf₁⟩, hp₁⟩ ⟨⟨f₂, hf₂⟩, hp₂⟩ heq
      have hpe₁ := (Finset.mem_filter.mp hp₁).2; have hpe₂ := (Finset.mem_filter.mp hp₂).2
      have hpair : ∀ {a b : Σ k, β k}, a = b → (f₁ a.1 a.2).1 = (f₂ a.1 a.2).1 →
          (f₁ b.1 b.2).1 = (f₂ b.1 b.2).1 := by rintro a _ rfl h; exact h
      refine Subtype.ext (Subtype.ext (funext fun i ↦ DFunLike.ext _ _ fun x ↦ Subtype.ext ?_))
      by_cases hx0 : (⟨i, x⟩ : Σ k, β k) = z₀
      · exact hpair hx0.symm ((congrArg (fun s : Σ a : T₁, T₂ a ↦ s.1.1) hpe₁).trans
          (congrArg (fun s : Σ a : T₁, T₂ a ↦ s.1.1) hpe₂).symm)
      · by_cases hx1 : (⟨i, x⟩ : Σ k, β k) = z₁
        · exact hpair hx1.symm ((hget hpe₁).trans (hget hpe₂).symm)
        · exact congrArg (fun g : ∀ i, β' i ↪ ↥(U' u₀ u₁ i) ↦ (g i ⟨x, hx0, hx1⟩).1)
            (congrArg Subtype.val heq)
    -- Step 4: Combine `|T₂ u₀| ≤ j z₁.1 ≤ C_bnd * u₁c z₁.1` with the falling-factorial product.
    have hT2_card : ∀ u₀ : T₁, Fintype.card (T₂ u₀) ≤ j z₁.1 := fun u₀ ↦
      (Fintype.card_le_of_injective (fun u : T₂ u₀ ↦ u.1.1.2)
        (fun ⟨u, hu1, _⟩ ⟨v, hv1, _⟩ huv ↦
          Subtype.ext (Subtype.ext (Prod.ext (hu1.trans hv1.symm) huv)))).trans_eq
        (Fintype.card_fin _)
    have hj_bnd : (j z₁.1 : ℝ) ≤ C_bnd * (u₁c z₁.1 : ℝ) := by
      have hd1 := hd_le z₁.1; simp only [↓reduceIte] at hd1; have hM1 := hβ_le z₁.1
      have hsub1 : (U z₁.1).card - Fintype.card (β z₁.1) + 1 ≤ u₁c z₁.1 := by
        have h1card := hcard_le z₁.1; dsimp only [u₁c]; split_ifs at hd1 ⊢ <;> omega
      rw [hinv z₁.1] at hsub1
      calc (j z₁.1 : ℝ) ≤ C_bnd * ((Fintype.card C * j z₁.1 - M z₁.1 + 1 : ℕ) : ℝ) :=
            (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))).mp (hbnd z₁.1 (by omega))
        _ ≤ C_bnd * (u₁c z₁.1 : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub1) hC0
    have hC_step_nonneg : 0 ≤ C_step :=
      mul_nonneg (pow_nonneg hC0 r) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hprod_eq : ∏ i : ι, ((U i).card.descFactorial (Fintype.card (β i)) : ℝ) =
        ((U z₀.1).card : ℝ) * (u₁c z₁.1 : ℝ) * ∏ i : ι,
          (((u₁c i - if i = z₁.1 then 1 else 0).descFactorial
            (b₁ i - if i = z₁.1 then 1 else 0)) : ℝ) := by
      rw [prod_descFactorial_update_pred (fun i ↦ (U i).card) (fun i ↦ Fintype.card (β i)) z₀.1
          (h1β₁.trans (hcard_le z₀.1)) h1β₁,
        prod_descFactorial_update_pred u₁c b₁ z₁.1 (h1b₁₂.trans (hb₁_le_u₁ z₁.1)) h1b₁₂,
        mul_assoc]
    have hpart : (validPairsForInv U β π).card = ∑ p : Σ u₀ : T₁, T₂ u₀,
        ((Finset.univ : Finset ↥(validPairsForInv U β π)).filter fun f ↦ pickPair f = p).card := by
      rw [← Fintype.card_coe (validPairsForInv U β π), ← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (fun f _ ↦ Finset.mem_univ (pickPair f))]
    calc ((validPairsForInv U β π).card : ℝ)
        = ∑ u₀ : T₁, ∑ u₁ : T₂ u₀, (((Finset.univ : Finset ↥(validPairsForInv U β π)).filter
            fun f ↦ pickPair f = ⟨u₀, u₁⟩).card : ℝ) := by
          rw [hpart, Nat.cast_sum, Fintype.sum_sigma (fun p ↦
            (((Finset.univ : Finset ↥(validPairsForInv U β π)).filter
              fun f ↦ pickPair f = p).card : ℝ))]
      _ ≤ ∑ u₀ : T₁, (Fintype.card (T₂ u₀) : ℝ) * C_step := Finset.sum_le_sum fun u₀ _ ↦ by
          refine (Finset.sum_le_sum fun u₁ _ ↦
            (Nat.cast_le.mpr (hfib_le ⟨u₀, u₁⟩)).trans (hstep_bnd u₀ u₁)).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ _u₀ : T₁, (j z₁.1 : ℝ) * C_step := Finset.sum_le_sum fun u₀ _ ↦
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hT2_card u₀)) hC_step_nonneg
      _ = ((U z₀.1).card : ℝ) * (j z₁.1 : ℝ) * C_step := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc]
      _ ≤ ((U z₀.1).card : ℝ) * (C_bnd * (u₁c z₁.1 : ℝ)) * C_step := by gcongr
      _ = C_bnd ^ (r + 1) * ∏ i : ι, ((U i).card.descFactorial (Fintype.card (β i)) : ℝ) := by
          rw [hprod_eq, pow_succ]; dsimp only [C_step]; ring

private lemma exists_col_involution {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq C] {j M : ι → ℕ} {U : ∀ i : ι, Finset (C × Fin (j i))}
    (f : ∀ i : ι, Fin (M i) ↪ ↥(U i)) (hf : ∀ c : C,
      Even (∑ i : ι, (Finset.univ.filter fun x : Fin (M i) ↦ ((f i x).1).1 = c).card)) :
    ∃ π : FixedPointFreeInvolution (Σ i : ι, Fin (M i)),
      f ∈ validPairsForInv U (fun i ↦ Fin (M i)) π := by
  let col : (Σ i : ι, Fin (M i)) → C := fun z ↦ ((f z.1 z.2).1).1
  have hev : ∀ c : C, Even (Fintype.card {z : Σ i : ι, Fin (M i) // col z = c}) := fun c ↦ by
    let eFib : {z : Σ i : ι, Fin (M i) // col z = c} ≃
        Σ i : ι, {x : Fin (M i) // ((f i x).1).1 = c} :=
      ⟨fun ⟨⟨i, x⟩, hx⟩ ↦ ⟨i, ⟨x, hx⟩⟩, fun ⟨i, ⟨x, hx⟩⟩ ↦ ⟨⟨i, x⟩, hx⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    rw [Fintype.card_congr eFib, Fintype.card_sigma]; simpa [Fintype.card_subtype] using hf c
  have hne : ∀ c : C, Nonempty (FixedPointFreeInvolution {z // col z = c}) := fun c ↦ by
    obtain ⟨t, ht⟩ := hev c
    rw [← Fintype.card_pos_iff, FixedPointFreeInvolution.card_of_card_eq_two_mul t (by omega)]
    exact pairingCount_pos t
  let σ := fun c ↦ Classical.choice (hne c)
  let g : (Σ i : ι, Fin (M i)) → (Σ i : ι, Fin (M i)) := fun z ↦ (σ (col z) ⟨z, rfl⟩).1
  have hg_col : ∀ z, col (g z) = col z := fun z ↦ (σ (col z) ⟨z, rfl⟩).2
  have hg_eq : ∀ z c (hc : col z = c), g z = (σ c ⟨z, hc⟩).1 := fun z c hc ↦ by subst hc; rfl
  refine ⟨FixedPointFreeInvolution.ofFun g (fun z ↦ ?_)
      (fun z hz ↦ (σ (col z)).apply_ne_self ⟨z, rfl⟩ (Subtype.ext hz)),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z ↦ (hg_col z).symm⟩⟩
  rw [hg_eq (g z) (col z) (hg_col z)]; change (σ (col z) (σ (col z) ⟨z, rfl⟩)).1 = z
  rw [(σ (col z)).apply_apply]

/-- General sequential socket-pairing upper bound for `multiPoolEvenPar`: under `M i ≤ |C| * j i`,
`∑ i, M i = 2 * r`, and uniform step factor `(j i) / (|C| * j i - M i + 1) ≤ C_bnd`
(for `M i ≠ 0`), the fraction of `multiPoolEvenPar` is at most `(2r - 1)!! * C_bnd ^ r`. -/
theorem card_multiPoolEvenPar_div_le {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [DecidableEq C] (j M : ι → ℕ) {C_bnd : ℝ} (hC0 : 0 ≤ C_bnd)
    (hM : ∀ i : ι, M i ≤ Fintype.card C * j i)
    (hbnd : ∀ i : ι, M i ≠ 0 → (j i : ℝ) / ((Fintype.card C * j i - M i + 1 : ℕ) : ℝ) ≤ C_bnd)
    {r : ℕ} (hsum : ∑ i : ι, M i = 2 * r) :
    ((multiPoolEvenPar (C := C) j M).card : ℝ) /
        (∏ i : ι, ((Fintype.card C * j i).choose (M i) : ℝ)) ≤
      (((2 * r - 1)‼ : ℕ) : ℝ) * C_bnd ^ r := by
  classical
  -- Step 1: Count stub labelings `goodEmb` over `multiPoolEvenPar` (`∏ (M i)!` per tuple).
  let U : ∀ i : ι, Finset (C × Fin (j i)) := fun _ ↦ Finset.univ
  let goodEmb : Finset (∀ i : ι, Fin (M i) ↪ ↥(U i)) := Finset.univ.filter fun f ↦
    ∀ c : C, Even (∑ i : ι, (Finset.univ.filter fun x : Fin (M i) ↦ ((f i x).1).1 = c).card)
  let imgOfEmb (f : ∀ i : ι, Fin (M i) ↪ ↥(U i)) (i : ι) : Finset (C × Fin (j i)) :=
    Finset.univ.image fun x ↦ (f i x).1
  have himg_col : ∀ f i c, (Finset.univ.filter fun b : Fin (j i) ↦ (c, b) ∈ imgOfEmb f i).card =
      (Finset.univ.filter fun x : Fin (M i) ↦ ((f i x).1).1 = c).card := fun f i c ↦ by
    refine (Finset.card_bij (fun x _ ↦ (f i x).1.2) ?_ ?_ ?_).symm
    · intro x hx; rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, Prod.ext hx.2 rfl⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_filter] at hx₁ hx₂
      exact (f i).injective (Subtype.ext (Prod.ext (hx₁.2.trans hx₂.2.symm) heq))
    · intro b hb; rw [Finset.mem_filter] at hb; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hb.2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hx⟩,
        congrArg Prod.snd hx⟩
  have hmaps : ∀ f ∈ goodEmb, imgOfEmb f ∈ multiPoolEvenPar (C := C) j M := fun f hf ↦ by
    rw [mem_multiPoolEvenPar]; refine ⟨fun i ↦ ?_, fun c ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h ↦
          (f i).injective (Subtype.ext (h : (f i a).1 = (f i b).1))),
        Finset.card_univ, Fintype.card_fin]
    · simp only [goodEmb, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simpa only [himg_col] using hf c
  have hfib_eq : ∀ A ∈ multiPoolEvenPar (C := C) j M,
      (goodEmb.filter fun f ↦ imgOfEmb f = A).card = ∏ i : ι, (M i)! := fun A hA ↦ by
    have hAcard : ∀ i, (A i).card = M i := (mem_multiPoolEvenPar.mp hA).1
    let eFib : ↥(goodEmb.filter fun f ↦ imgOfEmb f = A) ≃ ∀ i : ι, (Fin (M i) ≃ ↥(A i)) :=
      { toFun := fun ⟨f, hf⟩ i ↦ Equiv.ofBijective
          (fun x ↦ ⟨(f i x).1, (Finset.mem_filter.mp hf).2 ▸
            Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b h ↦ (f i).injective (Subtype.ext (congrArg (Subtype.val : ↥(A i) → _) h)),
             by rw [Fintype.card_fin, Fintype.card_coe, hAcard i]⟩)
        invFun := fun e ↦
          let f : ∀ i : ι, Fin (M i) ↪ ↥(U i) := fun i ↦
            ⟨fun x ↦ ⟨(e i x).1, Finset.mem_univ _⟩, fun a b h ↦
              (e i).injective (Subtype.ext (congrArg (Subtype.val : ↥(U i) → _) h))⟩
          have himg : imgOfEmb f = A := by
            ext i ⟨c, b⟩; simp only [imgOfEmb, Finset.mem_image, Finset.mem_univ, true_and, f]
            exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e i x).2, fun hm ↦ ⟨(e i).symm ⟨(c, b), hm⟩,
              congrArg Subtype.val ((e i).apply_symm_apply ⟨(c, b), hm⟩)⟩⟩
          ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c ↦ by
            simp only [← himg_col, himg]; exact (mem_multiPoolEvenPar.mp hA).2 c⟩, himg⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl)
        right_inv := fun _ ↦ funext fun _ ↦ Equiv.ext fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eFib, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hc : Fintype.card (Fin (M i)) = Fintype.card ↥(A i) := by
      rw [Fintype.card_fin, Fintype.card_coe, hAcard i]
    rw [← Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hc)),
      Fintype.card_perm, Fintype.card_fin]
  have hgood_eq : goodEmb.card = (multiPoolEvenPar (C := C) j M).card * ∏ i : ι, (M i)! := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib_eq, Finset.sum_const,
      smul_eq_mul]
  -- Step 2: Partition `goodEmb` by a witness within-column fixed-point-free involution `π`.
  have hgood_le_sum : goodEmb.card ≤ ∑ π : FixedPointFreeInvolution (Σ i : ι, Fin (M i)),
      (validPairsForInv U (fun i ↦ Fin (M i)) π).card := by
    simp_rw [← Fintype.card_coe (validPairsForInv U (fun i ↦ Fin (M i)) _)]
    rw [← Fintype.card_coe goodEmb, ← Fintype.card_sigma]
    have hinv_of : ∀ f ∈ goodEmb, ∃ π, f ∈ validPairsForInv U (fun i ↦ Fin (M i)) π :=
      fun f hf ↦ exists_col_involution f (Finset.mem_filter.mp hf).2
    refine Fintype.card_le_of_injective
      (fun f : ↥goodEmb ↦ ⟨Classical.choose (hinv_of f.1 f.2),
        ⟨f.1, Classical.choose_spec (hinv_of f.1 f.2)⟩⟩) ?_
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq; obtain ⟨hπ, hf⟩ := Sigma.ext_iff.mp heq
    have hcoe : ∀ {π₁ π₂ : FixedPointFreeInvolution (Σ i : ι, Fin (M i))}
        (x₁ : ↥(validPairsForInv U (fun i ↦ Fin (M i)) π₁))
        (x₂ : ↥(validPairsForInv U (fun i ↦ Fin (M i)) π₂)),
        π₁ = π₂ → x₁ ≍ x₂ → x₁.1 = x₂.1 := by
      rintro π₁ _ x₁ x₂ rfl hx; exact congrArg Subtype.val (eq_of_heq hx)
    exact Subtype.ext (hcoe ⟨f₁, Classical.choose_spec (hinv_of f₁ hf₁)⟩
      ⟨f₂, Classical.choose_spec (hinv_of f₂ hf₂)⟩ hπ hf)
  -- Step 3: Apply `card_validPairsForInv_le` across all `(2r - 1)!!` involutions and divide.
  have hU_card : ∀ i, (U i).card = Fintype.card C * j i := fun i ↦ by
    simp [U, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hcard_inv :
      Fintype.card (FixedPointFreeInvolution (Σ i : ι, Fin (M i))) = (2 * r - 1)‼ := by
    rw [FixedPointFreeInvolution.card_of_card_eq_two_mul r
        (by rw [Fintype.card_sigma]; simpa [Fintype.card_fin] using hsum),
      pairingCount_eq_doubleFactorial]
  have hdesc_eq : ∏ i : ι, (((Fintype.card C * j i).descFactorial (M i)) : ℝ) =
      (∏ i : ι, ((M i)! : ℝ)) * (∏ i : ι, ((Fintype.card C * j i).choose (M i) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (Fintype.card C * j i) (M i)
  have hle_prod : ((multiPoolEvenPar (C := C) j M).card : ℝ) * (∏ i : ι, ((M i)! : ℝ)) ≤
      (((2 * r - 1)‼ : ℕ) : ℝ) * C_bnd ^ r * (∏ i : ι, ((M i)! : ℝ)) *
        (∏ i : ι, ((Fintype.card C * j i).choose (M i) : ℝ)) := by
    calc ((multiPoolEvenPar (C := C) j M).card : ℝ) * (∏ i : ι, ((M i)! : ℝ))
        = (goodEmb.card : ℝ) := by exact_mod_cast hgood_eq.symm
      _ ≤ ∑ π : FixedPointFreeInvolution (Σ i : ι, Fin (M i)),
            ((validPairsForInv U (fun i ↦ Fin (M i)) π).card : ℝ) := by
          exact_mod_cast hgood_le_sum
      _ ≤ ∑ _π : FixedPointFreeInvolution (Σ i : ι, Fin (M i)),
            (C_bnd ^ r * ∏ i : ι, (((Fintype.card C * j i).descFactorial (M i)) : ℝ)) :=
          Finset.sum_le_sum fun π _ ↦ by
            simpa [Fintype.card_fin, hU_card] using card_validPairsForInv_le hC0 hbnd r U
              (fun i ↦ Fin (M i)) π (by simpa [Fintype.card_fin] using hsum)
              (fun i ↦ by rw [Fintype.card_fin, hU_card i]; exact hM i)
              (fun i ↦ by rw [Fintype.card_fin]) (fun i ↦ by rw [Fintype.card_fin, hU_card i])
      _ = (((2 * r - 1)‼ : ℕ) : ℝ) * C_bnd ^ r * (∏ i : ι, ((M i)! : ℝ)) *
            (∏ i : ι, ((Fintype.card C * j i).choose (M i) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_inv, nsmul_eq_mul, hdesc_eq]; ring
  rw [div_le_iff₀ (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.choose_pos (hM i)))]
  exact le_of_mul_le_mul_right (hle_prod.trans_eq (by ring))
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- `ρ`-parameterized sequential socket-pairing bound for `multiPoolEvenPar`: for `0 ≤ ρ < 1`,
`|C| > 0`, and `M i ≤ ρ |C| j i`, the fraction of `multiPoolEvenPar` is at most
`(∑ i, M i - 1)!! * (((1 + ρ) / (1 - ρ)^2) / |C|) ^ ((∑ i, M i) / 2)`. -/
theorem card_multiPoolEvenPar_div_le_rho {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [DecidableEq C] (j M : ι → ℕ) {ρ : ℝ}
    (hC : 0 < Fintype.card C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM : ∀ i : ι, (M i : ℝ) ≤ ρ * ((Fintype.card C * j i : ℕ) : ℝ)) :
    ((multiPoolEvenPar (C := C) j M).card : ℝ) /
        (∏ i : ι, ((Fintype.card C * j i).choose (M i) : ℝ)) ≤
      (((∑ i : ι, M i - 1)‼ : ℕ) : ℝ) *
        (((1 + ρ) / (1 - ρ) ^ 2) / (Fintype.card C : ℝ)) ^ ((∑ i : ι, M i) / 2) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hC_pos : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr hC
  by_cases hodd : Odd (∑ i : ι, M i)
  · rw [multiPoolEvenPar_eq_empty_of_odd hodd, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hodd; have hsum : ∑ i : ι, M i = 2 * r := by omega
    rw [hsum, show 2 * r / 2 = r by omega]
    refine card_multiPoolEvenPar_div_le j M (by positivity) (fun i ↦ ?_) (fun i hi ↦ ?_) hsum
    · exact_mod_cast (hM i).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ1.le)
    · have hj_pos : 0 < j i := by
        by_contra hj0; have hMi := hM i
        rw [Nat.eq_zero_of_not_pos hj0, mul_zero, Nat.cast_zero, mul_zero] at hMi
        have : (0 : ℝ) < M i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi); linarith
      have hjR_pos : (0 : ℝ) < j i := Nat.cast_pos.mpr hj_pos
      have hMle : M i ≤ Fintype.card C * j i := by
        exact_mod_cast (hM i).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ1.le)
      have hden_ge : (1 - ρ) * ((Fintype.card C : ℝ) * (j i : ℝ)) ≤
          ((Fintype.card C * j i - M i + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hMle, Nat.cast_mul, Nat.cast_one]
        have := hM i; rw [Nat.cast_mul] at this; linarith
      have hdiv1 : (j i : ℝ) / ((Fintype.card C * j i - M i + 1 : ℕ) : ℝ) ≤
          (1 / (1 - ρ)) / (Fintype.card C : ℝ) :=
        (div_le_div_of_nonneg_left hjR_pos.le (by positivity) hden_ge).trans_eq <| by
          have := hjR_pos.ne'; have := h1ρ.ne'; have := hC_pos.ne'; field_simp
      have hdiv2 : 1 / (1 - ρ) ≤ (1 + ρ) / (1 - ρ) ^ 2 := by
        rw [div_le_div_iff₀ h1ρ (sq_pos_of_pos h1ρ)]; nlinarith [sq_nonneg (1 - ρ)]
      exact hdiv1.trans (div_le_div_of_nonneg_right hdiv2 hC_pos.le)

end MultiPool

/-! ### 3. Bridges to `socketUniformProb` and 1/2/3-Pool Corollaries -/

universe u₁ u₂ u₃

section Bridges

private lemma socketUniformExpect_pi_equiv_preimage_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (hcard : ∀ i, Fintype.card (α i) = Fintype.card (β i))
    (B : ∀ i, Finset (β i)) (g : (∀ i, Finset (α i)) → ℝ) :
    socketUniformExpect (fun e : ∀ i, α i ≃ β i ↦
      g (fun i ↦ Finset.univ.filter fun a ↦ e i a ∈ B i)) =
      (∑ A ∈ Fintype.piFinset fun i ↦ Finset.powersetCard (B i).card Finset.univ, g A) /
        ∏ i : ι, ((Fintype.card (α i)).choose (B i).card : ℝ) := by
  -- Step 1: Compute single-pool fiber size via `socketUniformExpect_equiv_preimage_finset`.
  let pre (e : ∀ i, α i ≃ β i) (i : ι) : Finset (α i) :=
    Finset.univ.filter fun a ↦ e i a ∈ B i
  let P : Finset (∀ i, Finset (α i)) :=
    Fintype.piFinset fun i ↦ Finset.powersetCard (B i).card Finset.univ
  have hmap : ∀ e : ∀ i, α i ≃ β i, pre e ∈ P := fun e ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_bij (fun a _ ↦ e i a) (fun a ha ↦ (Finset.mem_filter.mp ha).2)
        (fun _ _ _ _ h ↦ (e i).injective h)
        fun b hb ↦ ⟨(e i).symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩, by simp⟩⟩
  have hfib_i : ∀ (i : ι) (A₀ : Finset (α i)),
      A₀ ∈ Finset.powersetCard (B i).card (Finset.univ : Finset (α i)) →
      ((Finset.univ.filter fun e : α i ≃ β i ↦
        (Finset.univ.filter fun a ↦ e a ∈ B i) = A₀).card : ℝ) =
      (Fintype.card (α i ≃ β i) : ℝ) / ((Fintype.card (α i)).choose (B i).card : ℝ) := by
    intro i A₀ hA₀
    have hlaw := socketUniformExpect_equiv_preimage_finset (hcard i) (B i)
      (fun A ↦ if A = A₀ then (1 : ℝ) else 0)
    rw [socketUniformExpect_def, Finset.sum_ite_eq' _ A₀, ite_eq_left hA₀,
      Finset.sum_boole] at hlaw
    have hpos : (0 : ℝ) < Fintype.card (α i ≃ β i) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Fintype.equivOfCardEq (hcard i)⟩)
    have hch : ((Fintype.card (α i)).choose (B i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (hcard i ▸ Finset.card_le_univ (B i))).ne'
    rw [div_eq_div_iff hpos.ne' hch, one_mul] at hlaw; exact (eq_div_iff hch).mpr hlaw
  -- Step 2: Multiply fibers across `i : ι` and average over `A ∈ P`.
  have hfib_all : ∀ A ∈ P,
      ((Finset.univ.filter fun e : ∀ i, α i ≃ β i ↦ pre e = A).card : ℝ) =
      (Fintype.card (∀ i, α i ≃ β i) : ℝ) /
        ∏ i : ι, ((Fintype.card (α i)).choose (B i).card : ℝ) := by
    intro A hA
    have hset : (Finset.univ.filter fun e : ∀ i, α i ≃ β i ↦ pre e = A) =
        Fintype.piFinset fun i ↦ Finset.univ.filter fun e : α i ≃ β i ↦
          (Finset.univ.filter fun a ↦ e a ∈ B i) = A i := by
      ext e; simp [pre, funext_iff, Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset, Nat.cast_prod,
      Finset.prod_congr rfl fun i _ ↦ hfib_i i (A i) (Fintype.mem_piFinset.mp hA i),
      Finset.prod_div_distrib, Fintype.card_pi, Nat.cast_prod]
  rw [socketUniformExpect_def]
  have hsum : (∑ e : ∀ i, α i ≃ β i, g (pre e)) =
      ((Fintype.card (∀ i, α i ≃ β i) : ℝ) /
        ∏ i : ι, ((Fintype.card (α i)).choose (B i).card : ℝ)) * ∑ A ∈ P, g A := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e _ ↦ hmap e), Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.sum_congr rfl (fun e he ↦ by rw [(Finset.mem_filter.mp he).2]),
      Finset.sum_const, nsmul_eq_mul, hfib_all A hA]
  have htot_pos : (Fintype.card (∀ i, α i ≃ β i) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun i ↦ Fintype.equivOfCardEq (hcard i)⟩)).ne'
  dsimp only [P] at hsum; rw [hsum]; field_simp

/-- Exact multi-pool uniform probability formula connecting `(∑ i, H(π_i)ᵀ 1_{S_i}) = 0` to
`multiPoolEvenPar`. -/
theorem socketUniformProb_pi_add_eq_zero_eq {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [DecidableEq C] (R : ι → Type*) [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (k j : ι → ℕ) (hbal : ∀ i : ι, Fintype.card (R i) * k i = Fintype.card C * j i)
    (S : ∀ i : ι, Finset (R i)) :
    socketUniformProb {π : ∀ i : ι, BipartiteSocketConfig (R i) C (k i) (j i) |
        (∑ i : ι, (π i).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S i)) = 0} =
      ((multiPoolEvenPar (C := C) j (fun i ↦ k i * (S i).card)).card : ℝ) /
        ∏ i : ι, ((Fintype.card C * j i).choose (k i * (S i).card) : ℝ) := by
  let eAll : (∀ i : ι, BipartiteSocketConfig (R i) C (k i) (j i)) ≃
      (∀ i : ι, (C × Fin (j i)) ≃ (R i × Fin (k i))) :=
    ⟨fun π i ↦ (π i).toEquiv.symm, fun e i ↦ ⟨(e i).symm⟩,
     fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  let B : ∀ i : ι, Finset (R i × Fin (k i)) := fun i ↦ S i ×ˢ Finset.univ
  have hBcard : ∀ i, (B i).card = k i * (S i).card := fun i ↦ by
    simp [B, Finset.card_product, mul_comm]
  have hc : ∀ i, Fintype.card (C × Fin (j i)) = Fintype.card (R i × Fin (k i)) := fun i ↦ by
    simpa [Fintype.card_prod] using (hbal i).symm
  let Φ : (∀ i : ι, Finset (C × Fin (j i))) → ℝ := fun A ↦
    if ∀ c : C, Even (∑ i : ι, (Finset.univ.filter fun b : Fin (j i) ↦ (c, b) ∈ A i).card)
    then 1 else 0
  rw [socketUniformProb_eq_expect_indicator, ← socketUniformExpect_equiv eAll.symm]
  have hcongr : (fun e : ∀ i : ι, (C × Fin (j i)) ≃ (R i × Fin (k i)) ↦
      ({π : ∀ i : ι, BipartiteSocketConfig (R i) C (k i) (j i) |
          (∑ i : ι, (π i).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S i)) = 0} : Set _).indicator
        (fun _ ↦ (1 : ℝ)) (eAll.symm e)) =
      fun e ↦ Φ (fun i ↦ Finset.univ.filter fun x ↦ e i x ∈ B i) := by
    ext e
    have hiff : (∑ i : ι, (eAll.symm e i).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S i)) = 0 ↔
        ∀ c : C, Even (∑ i : ι, (Finset.univ.filter fun b : Fin (j i) ↦
          (c, b) ∈ Finset.univ.filter fun x ↦ e i x ∈ B i).card) := by
      rw [funext_iff]; refine forall_congr' fun c ↦ ?_
      simp only [Finset.sum_apply, Pi.zero_apply, eAll,
        BipartiteSocketConfig.transpose_mulVec_socketIndicatorVec_apply, ← Nat.cast_sum,
        ZMod.natCast_eq_zero_iff, even_iff_two_dvd, B, Equiv.coe_fn_symm_mk, Equiv.symm_symm,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    simp only [Set.indicator_apply, Set.mem_ofPred, hiff, Φ]
  rw [hcongr, socketUniformExpect_pi_equiv_preimage_finset _ _ hc B Φ]
  simp only [Fintype.card_prod, Fintype.card_fin, hBcard]
  congr 1; dsimp only [Φ]; rw [Finset.sum_boole, multiPoolEvenPar_def]

/-- Odd total active-socket weight annihilates the multi-pool zero-syndrome probability. -/
theorem socketUniformProb_pi_add_eq_zero_eq_zero_of_odd {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [DecidableEq C] (R : ι → Type*) [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (k j : ι → ℕ) (hbal : ∀ i : ι, Fintype.card (R i) * k i = Fintype.card C * j i)
    (S : ∀ i : ι, Finset (R i)) (hodd : Odd (∑ i : ι, k i * (S i).card)) :
    socketUniformProb {π : ∀ i : ι, BipartiteSocketConfig (R i) C (k i) (j i) |
        (∑ i : ι, (π i).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S i)) = 0} = 0 := by
  rw [socketUniformProb_pi_add_eq_zero_eq R k j hbal S, multiPoolEvenPar_eq_empty_of_odd hodd,
    Finset.card_empty, Nat.cast_zero, zero_div]

/-- General multi-pool sequential socket-pairing upper bound for `socketUniformProb`. -/
theorem socketUniformProb_pi_add_eq_zero_le_pairing {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [DecidableEq C] (R : ι → Type*) [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (k j : ι → ℕ) (hC : 0 < Fintype.card C)
    (hbal : ∀ i : ι, Fintype.card (R i) * k i = Fintype.card C * j i)
    (S : ∀ i : ι, Finset (R i)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM : ∀ i : ι, ((k i * (S i).card : ℕ) : ℝ) ≤ ρ * ((Fintype.card C * j i : ℕ) : ℝ)) :
    socketUniformProb {π : ∀ i : ι, BipartiteSocketConfig (R i) C (k i) (j i) |
        (∑ i : ι, (π i).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S i)) = 0} ≤
      ((((∑ i : ι, k i * (S i).card) - 1)‼ : ℕ) : ℝ) *
        (((1 + ρ) / (1 - ρ) ^ 2) / (Fintype.card C : ℝ)) ^
          ((∑ i : ι, k i * (S i).card) / 2) := by
  rw [socketUniformProb_pi_add_eq_zero_eq R k j hbal S]
  exact card_multiPoolEvenPar_div_le_rho j (fun i ↦ k i * (S i).card) hC hρ0 hρ1 hM

private def configCongrLeft {R R' C : Type*} {k j : ℕ} (e : R' ≃ R) :
    BipartiteSocketConfig R C k j ≃ BipartiteSocketConfig R' C k j where
  toFun π := ⟨(e.prodCongr (Equiv.refl (Fin k))).trans π.toEquiv⟩
  invFun π' := ⟨(e.symm.prodCongr (Equiv.refl (Fin k))).trans π'.toEquiv⟩
  left_inv π := BipartiteSocketConfig.ext (Equiv.ext fun ⟨r, a⟩ ↦ by simp)
  right_inv π' := BipartiteSocketConfig.ext (Equiv.ext fun ⟨r, a⟩ ↦ by simp)

private lemma transpose_mulVec_configCongrLeft {R R' C : Type*} {k j : ℕ}
    [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R'] [DecidableEq C]
    (e : R' ≃ R) (π : BipartiteSocketConfig R C k j) (S : Finset R) :
    (configCongrLeft e π).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S.map e.symm.toEmbedding) =
      π.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S := by
  ext c; simp only [BipartiteSocketConfig.transpose_mulVec_socketIndicatorVec_apply]
  congr 2; ext b; simp [configCongrLeft]

/-- Direct three-pool sequential socket-pairing upper bound matching
`SocketEnumerator.socketUniformProb_threePool_add_eq_zero`. -/
theorem socketUniformProb_threePool_add_eq_zero_le_pairing
    {R₁ : Type u₁} {R₂ : Type u₂} {R₃ : Type u₃} {C : Type*} {k₁ j₁ k₂ j₂ k₃ j₃ : ℕ}
    [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]
    [Fintype R₃] [DecidableEq R₃] [Fintype C] [DecidableEq C]
    (hC : 0 < Fintype.card C)
    (hbal₁ : Fintype.card R₁ * k₁ = Fintype.card C * j₁)
    (hbal₂ : Fintype.card R₂ * k₂ = Fintype.card C * j₂)
    (hbal₃ : Fintype.card R₃ * k₃ = Fintype.card C * j₃)
    (S₁ : Finset R₁) (S₂ : Finset R₂) (S₃ : Finset R₃) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM₁ : ((k₁ * S₁.card : ℕ) : ℝ) ≤ ρ * ((Fintype.card C * j₁ : ℕ) : ℝ))
    (hM₂ : ((k₂ * S₂.card : ℕ) : ℝ) ≤ ρ * ((Fintype.card C * j₂ : ℕ) : ℝ))
    (hM₃ : ((k₃ * S₃.card : ℕ) : ℝ) ≤ ρ * ((Fintype.card C * j₃ : ℕ) : ℝ)) :
    socketUniformProb {π : BipartiteSocketConfig R₁ C k₁ j₁ ×
        BipartiteSocketConfig R₂ C k₂ j₂ × BipartiteSocketConfig R₃ C k₃ j₃ |
      π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π.2.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ +
        π.2.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₃ = 0} ≤
      ((((k₁ * S₁.card + k₂ * S₂.card + k₃ * S₃.card) - 1)‼ : ℕ) : ℝ) *
        (((1 + ρ) / (1 - ρ) ^ 2) / (Fintype.card C : ℝ)) ^
          ((k₁ * S₁.card + k₂ * S₂.card + k₃ * S₃.card) / 2) := by
  -- Step 1: Lift `R₁, R₂, R₃` into a common universe `max u₁ u₂ u₃` indexed by `Fin 3`.
  let R : Fin 3 → Type (max u₁ u₂ u₃)
    | 0 => ULift.{max u₁ u₂ u₃} R₁
    | 1 => ULift.{max u₁ u₂ u₃} R₂
    | 2 => ULift.{max u₁ u₂ u₃} R₃
  let instF : ∀ i : Fin 3, Fintype (R i) :=
    fun | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance
  let instD : ∀ i : Fin 3, DecidableEq (R i) :=
    fun | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance
  let k : Fin 3 → ℕ := ![k₁, k₂, k₃]; let j : Fin 3 → ℕ := ![j₁, j₂, j₃]
  let e₁ : R 0 ≃ R₁ := Equiv.ulift
  let e₂ : R 1 ≃ R₂ := Equiv.ulift
  let e₃ : R 2 ≃ R₃ := Equiv.ulift
  let S : ∀ i : Fin 3, Finset (R i)
    | 0 => S₁.map e₁.symm.toEmbedding
    | 1 => S₂.map e₂.symm.toEmbedding
    | 2 => S₃.map e₃.symm.toEmbedding
  -- Step 2: Transport the zero-syndrome event across `eAll` and invoke the `ι`-indexed bound.
  let eAll : (BipartiteSocketConfig R₁ C k₁ j₁ × BipartiteSocketConfig R₂ C k₂ j₂ ×
      BipartiteSocketConfig R₃ C k₃ j₃) ≃
        (∀ i : Fin 3, BipartiteSocketConfig (R i) C (k i) (j i)) :=
    { toFun := fun π ↦ fun
        | 0 => configCongrLeft e₁ π.1
        | 1 => configCongrLeft e₂ π.2.1
        | 2 => configCongrLeft e₃ π.2.2
      invFun := fun π ↦ ((configCongrLeft e₁).symm (π 0), (configCongrLeft e₂).symm (π 1),
        (configCongrLeft e₃).symm (π 2))
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (Equiv.symm_apply_apply _ _)
        (Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _))
      right_inv := fun π ↦ funext fun i ↦ by fin_cases i <;> exact Equiv.apply_symm_apply _ _ }
  have hpre : {π : BipartiteSocketConfig R₁ C k₁ j₁ × BipartiteSocketConfig R₂ C k₂ j₂ ×
        BipartiteSocketConfig R₃ C k₃ j₃ |
      π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π.2.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ +
        π.2.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₃ = 0} =
      eAll ⁻¹' {π' : ∀ i : Fin 3, BipartiteSocketConfig (R i) C (k i) (j i) |
        (∑ i : Fin 3, (π' i).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S i)) = 0} := by
    ext π; simp only [Set.mem_ofPred, Set.mem_preimage, Fin.sum_univ_three]
    have h0 : (eAll π 0).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S 0) =
        π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ :=
      transpose_mulVec_configCongrLeft e₁ π.1 S₁
    have h1 : (eAll π 1).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S 1) =
        π.2.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ :=
      transpose_mulVec_configCongrLeft e₂ π.2.1 S₂
    have h2 : (eAll π 2).parityCheckMatrixᵀ *ᵥ socketIndicatorVec (S 2) =
        π.2.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₃ :=
      transpose_mulVec_configCongrLeft e₃ π.2.2 S₃
    rw [h0, h1, h2]
  rw [hpre, socketUniformProb_preimage_equiv]
  have hsum : ∑ i : Fin 3, k i * (S i).card = k₁ * S₁.card + k₂ * S₂.card + k₃ * S₃.card := by
    simp [Fin.sum_univ_three, k, S, Finset.card_map]
  rw [← hsum]
  refine @socketUniformProb_pi_add_eq_zero_le_pairing (Fin 3) C _ _ _ _ R instF instD
    k j hC ?_ S ρ hρ0 hρ1 ?_
  · intro i; fin_cases i <;>
      first | simpa [R, k, j, Fintype.card_ulift] using hbal₁
            | simpa [R, k, j, Fintype.card_ulift] using hbal₂
            | simpa [R, k, j, Fintype.card_ulift] using hbal₃
  · intro i; fin_cases i <;>
      first | simpa [k, j, S, Finset.card_map] using hM₁
            | simpa [k, j, S, Finset.card_map] using hM₂
            | simpa [k, j, S, Finset.card_map] using hM₃

/-- Direct two-pool sequential socket-pairing upper bound for `BipartiteSocketConfig` pairs. -/
theorem socketUniformProb_twoPool_add_eq_zero_le_pairing
    {R₁ : Type u₁} {R₂ : Type u₂} {C : Type*} {k₁ j₁ k₂ j₂ : ℕ}
    [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂] [Fintype C] [DecidableEq C]
    (hC : 0 < Fintype.card C)
    (hbal₁ : Fintype.card R₁ * k₁ = Fintype.card C * j₁)
    (hbal₂ : Fintype.card R₂ * k₂ = Fintype.card C * j₂)
    (S₁ : Finset R₁) (S₂ : Finset R₂) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM₁ : ((k₁ * S₁.card : ℕ) : ℝ) ≤ ρ * ((Fintype.card C * j₁ : ℕ) : ℝ))
    (hM₂ : ((k₂ * S₂.card : ℕ) : ℝ) ≤ ρ * ((Fintype.card C * j₂ : ℕ) : ℝ)) :
    socketUniformProb {π : BipartiteSocketConfig R₁ C k₁ j₁ × BipartiteSocketConfig R₂ C k₂ j₂ |
      π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ = 0} ≤
      ((((k₁ * S₁.card + k₂ * S₂.card) - 1)‼ : ℕ) : ℝ) *
        (((1 + ρ) / (1 - ρ) ^ 2) / (Fintype.card C : ℝ)) ^
          ((k₁ * S₁.card + k₂ * S₂.card) / 2) := by
  let π₀ : BipartiteSocketConfig Empty C 0 0 := ⟨Equiv.equivOfIsEmpty _ _⟩
  let e23 : (BipartiteSocketConfig R₁ C k₁ j₁ × BipartiteSocketConfig R₂ C k₂ j₂) ≃
      (BipartiteSocketConfig R₁ C k₁ j₁ × BipartiteSocketConfig R₂ C k₂ j₂ ×
        BipartiteSocketConfig Empty C 0 0) :=
    ⟨fun p ↦ (p.1, p.2, π₀), fun p ↦ (p.1, p.2.1), fun _ ↦ rfl,
     fun p ↦ Prod.ext rfl (Prod.ext rfl (BipartiteSocketConfig.ext (Equiv.ext fun x ↦
       isEmptyElim x.1)))⟩
  have hpre : {π : BipartiteSocketConfig R₁ C k₁ j₁ × BipartiteSocketConfig R₂ C k₂ j₂ |
      π.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ = 0} =
      e23 ⁻¹' {π' | π'.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ +
        π'.2.1.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₂ +
        π'.2.2.parityCheckMatrixᵀ *ᵥ socketIndicatorVec (∅ : Finset Empty) = 0} := by
    ext p; simp [e23]
  rw [hpre, socketUniformProb_preimage_equiv]
  simpa using socketUniformProb_threePool_add_eq_zero_le_pairing (R₃ := Empty) hC hbal₁ hbal₂
    rfl S₁ S₂ ∅ hρ0 hρ1 hM₁ hM₂ (by simp)

/-- Direct one-pool sequential socket-pairing upper bound for `H(π)ᵀ 1_{S₁} = 0`. -/
theorem socketUniformProb_onePool_transpose_eq_zero_le_pairing
    {R₁ C : Type*} {k₁ j₁ : ℕ}
    [Fintype R₁] [DecidableEq R₁] [Fintype C] [DecidableEq C]
    (hC : 0 < Fintype.card C)
    (hbal₁ : Fintype.card R₁ * k₁ = Fintype.card C * j₁)
    (S₁ : Finset R₁) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM₁ : ((k₁ * S₁.card : ℕ) : ℝ) ≤ ρ * ((Fintype.card C * j₁ : ℕ) : ℝ)) :
    socketUniformProb {π : BipartiteSocketConfig R₁ C k₁ j₁ |
        π.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ = 0} ≤
      ((((k₁ * S₁.card) - 1)‼ : ℕ) : ℝ) *
        (((1 + ρ) / (1 - ρ) ^ 2) / (Fintype.card C : ℝ)) ^ ((k₁ * S₁.card) / 2) := by
  let eAll : BipartiteSocketConfig R₁ C k₁ j₁ ≃ (∀ _ : Unit, BipartiteSocketConfig R₁ C k₁ j₁) :=
    ⟨fun π _ ↦ π, fun π ↦ π (), fun _ ↦ rfl, fun _ ↦ funext fun () ↦ rfl⟩
  have hpre : {π : BipartiteSocketConfig R₁ C k₁ j₁ |
        π.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁ = 0} =
      eAll ⁻¹' {π' : ∀ _ : Unit, BipartiteSocketConfig R₁ C k₁ j₁ |
        (∑ i : Unit, (π' i).parityCheckMatrixᵀ *ᵥ socketIndicatorVec S₁) = 0} := by
    ext π; simp [eAll]
  rw [hpre, socketUniformProb_preimage_equiv]
  simpa using socketUniformProb_pi_add_eq_zero_le_pairing (ι := Unit) (fun _ ↦ R₁)
    (fun _ ↦ k₁) (fun _ ↦ j₁) hC (fun _ ↦ hbal₁) (fun _ ↦ S₁) hρ0 hρ1 (fun _ ↦ hM₁)

end Bridges

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 4` -/

section Witness

/-- Concrete non-vacuity witness on `Fin 4` checking both the one-pool intra-row pair-subset
and Stirling bounds and the multi-pool sequential socket-pairing probability bounds (with strictly
positive event probability). -/
theorem exists_socketPairing_fin4_witness :
    (evenCheckPoly 2 ^ 4).coeff (2 * 1) ≤ (((4 * (2 : ℕ).choose 2).choose 1 : ℕ) : ℝ) ∧
    socketOuterAvgWeight 4 4 2 2 1 ≤
      ((4 : ℕ).choose 1 : ℝ) * (((4 * (2 : ℕ).choose 2).choose (2 * 1 / 2) : ℕ) : ℝ) /
        ((4 * 2).choose (2 * 1) : ℝ) ∧
    (((4 * (2 : ℕ).choose 2).choose 1 : ℕ) : ℝ) / ((4 * 2).choose (2 * 1) : ℝ) ≤
      Real.sqrt 2 * ((((2 - 1 : ℕ) : ℝ) * (2 * (1 : ℝ)) /
        (Real.exp 1 * (1 - (1 / 2 : ℝ)) ^ 2 * ((4 * 2 : ℕ) : ℝ))) ^ 1) ∧
    0 < socketUniformProb {π : BipartiteSocketConfig (Fin 4) (Fin 4) 2 2 |
      π.parityCheckMatrixᵀ *ᵥ socketIndicatorVec ({0} : Finset (Fin 4)) = 0} ∧
    socketUniformProb {π : BipartiteSocketConfig (Fin 4) (Fin 4) 2 2 |
      π.parityCheckMatrixᵀ *ᵥ socketIndicatorVec ({0} : Finset (Fin 4)) = 0} ≤
      ((((2 * ({0} : Finset (Fin 4)).card) - 1)‼ : ℕ) : ℝ) *
        (((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ^ 2) / (Fintype.card (Fin 4) : ℝ)) ^
          ((2 * ({0} : Finset (Fin 4)).card) / 2) := by
  refine ⟨coeff_evenCheckPoly_pow_le_choose_mul_choose_two 2 4 1,
    socketOuterAvgWeight_le_choose_mul_choose_div (by decide), ?_, ?_,
    @socketUniformProb_onePool_transpose_eq_zero_le_pairing (Fin 4) (Fin 4) 2 2 _ _ _ _
      (by decide) rfl {0} (1 / 2) (by norm_num) (by norm_num) (by norm_num)⟩
  · simpa using @choose_mul_choose_two_div_choose_two_mul_le 4 4 2 2 1 (1 / 2)
      (by decide) (by decide) rfl (by norm_num) (by norm_num) (by norm_num)
  · classical rw [socketUniformProb_def]
    refine div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨⟨Equiv.refl _⟩, ?_⟩))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨⟨Equiv.refl _⟩, Finset.mem_univ _⟩))
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    ext c
    simp only [Pi.zero_apply, BipartiteSocketConfig.transpose_mulVec_socketIndicatorVec_apply,
      Equiv.refl_symm, Equiv.coe_refl]
    fin_cases c <;> decide

end Witness

end InformationTheory
