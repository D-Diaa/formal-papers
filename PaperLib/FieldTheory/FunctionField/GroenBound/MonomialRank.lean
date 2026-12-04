/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.GroenBound.MatrixRank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Monomial Shift-Register Upper Bound and Vanishing for Iterated Step Matrices

This module complements `PaperLib.FieldTheory.FunctionField.GroenBound.MatrixRank` by establishing
the matching rank upper bound and height-vanishing criterion for monomial `p`-section polynomial
matrices (`A τ j` supported only at degree `(j - τ) * (p * B + 1)`):

* `PaperLib.FunctionField.GroenMatrix.card_monoSurvFinset`: exact cardinality
  `k0 * Nat.choose (n + r + 1) (r + 2)` of the surviving index set `monoSurvFinset p k0 n r`.
* `PaperLib.FunctionField.GroenMatrix.rank_prodStepMatrix_monomial_le`: matching rank upper bound
  `(prodStepMatrix p (k0 * p ^ r) n r As).rank ≤ k0 * Nat.choose (n + r + 1) (r + 2)`.
* `PaperLib.FunctionField.GroenMatrix.prodStepMatrix_monomial_eq_zero_of_eq_height`: exact vanishing
  `prodStepMatrix p (p ^ (h - 1)) (p - 1) h As = 0` at height `r = h`.
-/

open scoped Polynomial BigOperators

public section

namespace PaperLib.FunctionField.GroenMatrix

/-- Sum of base-`p` digit complements of the bottom `r` digits of `i`:
`∑ s ∈ range r, (p - 1 - (i / p ^ s) % p)`. -/
def digitCompSum (p r i : ℕ) : ℕ :=
  ∑ s ∈ Finset.range r, (p - 1 - (i / p ^ s) % p)

@[simp]
lemma digitCompSum_zero (p i : ℕ) : digitCompSum p 0 i = 0 := by
  simp [digitCompSum]

lemma digitCompSum_succ (p r i : ℕ) :
    digitCompSum p (r + 1) i = (p - 1 - i % p) + digitCompSum p r (i / p) := by
  unfold digitCompSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [pow_succ', Nat.div_div_eq_div_mul]

/-- The set of surviving indices `(i, j) ∈ triIdxFinset (k0 * p ^ r) n` with
`digitCompSum p r i ≤ j`. -/
def monoSurvFinset (p k0 n r : ℕ) : Finset (ℕ × ℕ) :=
  (triIdxFinset (k0 * p ^ r) n).filter fun ij ↦ digitCompSum p r ij.1 ≤ ij.2

/-- Exact cardinality of `monoSurvFinset p k0 n r`: `k0 * Nat.choose (n + r + 1) (r + 2)`. -/
theorem card_monoSurvFinset {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ (r : ℕ) {n k0 : ℕ} (_hnp : n ≤ p),
      (monoSurvFinset p k0 n r).card = k0 * Nat.choose (n + r + 1) (r + 2)
  | 0, n, k0, _ => by
    have heq : monoSurvFinset p k0 n 0 = triIdxFinset k0 n := by
      ext ij; simp [monoSurvFinset]
    rw [heq, add_zero]
    have hsplit : (triIdxFinset k0 n).card = ∑ j ∈ Finset.range n, (n - j) * k0 := by
      have : triIdxFinset k0 n =
          (Finset.range n).biUnion
            (fun j ↦ (Finset.range ((n - j) * k0)).image (fun i ↦ (i, j))) := by
        ext ⟨i, j⟩; simp [mem_triIdxFinset_iff]
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
      · intro j1 _ j2 _ hne
        refine Finset.disjoint_left.mpr ?_
        rintro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    rw [hsplit]
    have hsum : ∑ j ∈ Finset.range n, (n - j) * k0 = k0 * ∑ j ∈ Finset.range n, (n - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum]; congr 1
    have h2 : ∑ j ∈ Finset.range n, (n - j) = ∑ m ∈ Finset.range n, (m + 1) := by
      rw [← Finset.sum_range_reflect (fun j ↦ j + 1) n]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; omega
    rw [h2]
    simpa [Nat.choose_one_right] using sum_choose_hockeyStick n 0
  | r + 1, n, k0, hnp => by
    have hp_pos : 0 < p := by omega
    have hpart : monoSurvFinset p k0 n (r + 1) =
        (Finset.range n).biUnion fun m ↦
          (monoSurvFinset p k0 (m + 1) r).image
            (fun ij' ↦ (p * ij'.1 + (p - 1 - (n - 1 - m)), ij'.2 + (n - 1 - m))) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, monoSurvFinset,
        Finset.mem_filter, mem_triIdxFinset_iff, digitCompSum_succ]
      constructor
      · rintro ⟨⟨hj_lt, hi_lt⟩, hsum⟩
        set a0 := p - 1 - i % p
        have hsum' : a0 + digitCompSum p r (i / p) ≤ j := hsum
        have ha0_le_j : a0 ≤ j := by omega
        have ha0_lt_n : a0 < n := lt_of_le_of_lt ha0_le_j hj_lt
        have hsum_sub : digitCompSum p r (i / p) ≤ j - a0 := by omega
        refine ⟨n - 1 - a0, by omega, (i / p, j - a0), ⟨⟨by omega, ?_⟩, hsum_sub⟩, ?_⟩
        · have hsub1 : (n - 1 - a0 + 1) - (j - a0) = n - j := by omega
          rw [hsub1]
          have hpow : (n - j) * (k0 * p ^ (r + 1)) = p * ((n - j) * (k0 * p ^ r)) := by
            rw [pow_succ']; ring
          rw [hpow, mul_comm p] at hi_lt
          exact (Nat.div_lt_iff_lt_mul hp_pos).mpr hi_lt
        · apply Prod.ext
          · have hsub : n - 1 - (n - 1 - a0) = a0 := by omega
            have hmod : i % p < p := Nat.mod_lt i hp_pos
            have hmod2 : p - 1 - a0 = i % p := by omega
            rw [hsub, hmod2]
            exact Nat.div_add_mod i p
          · omega
      · rintro ⟨m, hmn, ⟨i', j'⟩, ⟨⟨hj'_lt, hi'_lt⟩, hsum'⟩, heq⟩
        dsimp only at hj'_lt hi'_lt hsum' heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have ha0_lt_p : n - 1 - m < p := by omega
        have hmod_lt : p - 1 - (n - 1 - m) < p := by omega
        have hmod_eq : (p * i' + (p - 1 - (n - 1 - m))) % p = p - 1 - (n - 1 - m) := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
        have hdiv_eq : (p * i' + (p - 1 - (n - 1 - m))) / p = i' := by
          rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hmod_lt, add_zero]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have hsub : n - (j' + (n - 1 - m)) = m + 1 - j' := by omega
          rw [hsub]
          have hpow : (m + 1 - j') * (k0 * p ^ (r + 1)) =
              p * ((m + 1 - j') * (k0 * p ^ r)) := by
            rw [pow_succ']; ring
          rw [hpow]
          have hle : i' + 1 ≤ (m + 1 - j') * (k0 * p ^ r) := hi'_lt
          have hmul := Nat.mul_le_mul_left p hle
          rw [mul_add, mul_one] at hmul
          omega
        · rw [hmod_eq, hdiv_eq]
          omega
    rw [hpart, Finset.card_biUnion]
    · have hcard_each : ∀ m ∈ Finset.range n,
          ((monoSurvFinset p k0 (m + 1) r).image
            (fun ij' ↦ (p * ij'.1 + (p - 1 - (n - 1 - m)), ij'.2 + (n - 1 - m)))).card =
            k0 * Nat.choose (m + (r + 1) + 1) ((r + 1) + 1) := by
        intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.card_image_of_injective]
        · rw [card_monoSurvFinset hp2 r (by omega)]
          have : m + 1 + r + 1 = m + (r + 1) + 1 := by omega
          rw [this]
        · intro x1 x2 h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          have hi : p * x1.1 = p * x2.1 := by omega
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp_pos hi) (by omega)
      rw [Finset.sum_congr rfl hcard_each, ← Finset.mul_sum, sum_choose_hockeyStick n (r + 1)]
    · intro m1 hm1 m2 hm2 hne
      simp only [Finset.mem_coe, Finset.mem_range] at hm1 hm2
      refine Finset.disjoint_left.mpr ?_
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨⟨i1, j1⟩, _, heq1⟩ := h1
      obtain ⟨⟨i2, j2⟩, _, heq2⟩ := h2
      have hi1 : i = p * i1 + (p - 1 - (n - 1 - m1)) := (Prod.mk.inj heq1).1.symm
      have hi2 : i = p * i2 + (p - 1 - (n - 1 - m2)) := (Prod.mk.inj heq2).1.symm
      have hlt1 : p - 1 - (n - 1 - m1) < p := by omega
      have hlt2 : p - 1 - (n - 1 - m2) < p := by omega
      have hmod1 : i % p = p - 1 - (n - 1 - m1) := by
        rw [hi1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
      have hmod2 : i % p = p - 1 - (n - 1 - m2) := by
        rw [hi2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      omega

/-- One-step monomial shift register on `ℕ × ℕ`: `(i, j) ↦ some ((p - 1 - i % p) * B + i / p,
j - (p - 1 - i % p))` when `p - 1 - i % p ≤ j`, else `none`. -/
def monoShift (p B : ℕ) (ij : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let a0 := p - 1 - ij.1 % p
  if a0 ≤ ij.2 then some (a0 * B + ij.1 / p, ij.2 - a0) else none

/-- `r`-fold iteration of `monoShift`. -/
def monoShiftIter (p B : ℕ) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, ij => some ij
  | r + 1, ij => (monoShift p B ij).bind (monoShiftIter p B r)

/-- When `p ^ r ∣ p * B`, survival of `monoShiftIter p B r ij` forces
`digitCompSum p r ij.1 ≤ ij.2`. -/
theorem digitCompSum_le_of_monoShiftIter_ne_none {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ (r B : ℕ) (ij : ℕ × ℕ), p ^ r ∣ p * B →
      monoShiftIter p B r ij ≠ none → digitCompSum p r ij.1 ≤ ij.2
  | 0, _, _, _, _ => by simp
  | r + 1, B, ij, hdvd, hne => by
    have hp_pos : 0 < p := by omega
    simp only [monoShiftIter, monoShift] at hne
    split_ifs at hne with ha0
    · dsimp only [Option.bind] at hne
      have hdvd' : p ^ r ∣ B := by
        rw [pow_succ'] at hdvd
        exact (mul_dvd_mul_iff_left (by omega)).mp hdvd
      have hdvd_next : p ^ r ∣ p * B := dvd_mul_of_dvd_right hdvd' p
      have hih := digitCompSum_le_of_monoShiftIter_ne_none hp2 r B
        ((p - 1 - ij.1 % p) * B + ij.1 / p, ij.2 - (p - 1 - ij.1 % p)) hdvd_next hne
      have hdcs_eq : digitCompSum p r ((p - 1 - ij.1 % p) * B + ij.1 / p) =
          digitCompSum p r (ij.1 / p) := by
        unfold digitCompSum
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        have hps_dvd : p ^ (s + 1) ∣ B := dvd_trans (Nat.pow_dvd_pow p hs) hdvd'
        obtain ⟨c, hc⟩ := hps_dvd
        have hdiv : ((p - 1 - ij.1 % p) * B + ij.1 / p) / p ^ s =
            (p - 1 - ij.1 % p) * c * p + (ij.1 / p) / p ^ s := by
          have : (p - 1 - ij.1 % p) * B = p ^ s * ((p - 1 - ij.1 % p) * c * p) := by
            rw [hc, pow_succ]; ring
          rw [this, Nat.mul_add_div (pow_pos hp_pos s)]
        rw [hdiv, mul_comm _ p, Nat.mul_add_mod]
      rw [hdcs_eq] at hih
      rw [digitCompSum_succ]
      omega
    · exact absurd rfl hne

/-- Column-support bound for a monomial step matrix: if `A τ j` is supported only at degree
`(j - τ) * (p * B + 1)`, then every entry `(uτ, ij)` with `monoShift p B ij.1 ≠ some uτ.1` is `0`.
-/
lemma stepMatrix_monomial_eq_zero_of_ne_monoShift {k : Type*} [Semiring k]
    {p B n : ℕ} (hp2 : 2 ≤ p) (hnp : n ≤ p)
    {A : ℕ → ℕ → k[X]}
    (hmono : ∀ τ j m, τ ≤ j → j < n → m ≠ (j - τ) * (p * B + 1) → (A τ j).coeff m = 0)
    {uτ ij : triIdxFinset B n} (hne : monoShift p B ij.1 ≠ some uτ.1) :
    stepMatrix p B n A uτ ij = 0 := by
  have hp_pos : 0 < p := by omega
  rw [stepMatrix_apply]
  split_ifs with hcond
  · obtain ⟨hτ_le, hi_le⟩ := hcond
    have hij_m := mem_triIdxFinset_iff.mp ij.2
    refine hmono uτ.1.2 ij.1.2 _ hτ_le hij_m.1 ?_
    intro heq
    apply hne
    have hjt_lt : ij.1.2 - uτ.1.2 < p := by omega
    have hsum : p * (uτ.1.1 + 1) = ij.1.1 + 1 + (ij.1.2 - uτ.1.2) * (p * B + 1) := by omega
    have hmod : ij.1.2 - uτ.1.2 = p - 1 - ij.1.1 % p := by
      have h1 := congr_arg (· % p) hsum
      have hr : ij.1.1 + 1 + (ij.1.2 - uτ.1.2) * (p * B + 1) =
          p * ((ij.1.2 - uτ.1.2) * B) + (ij.1.1 + 1 + (ij.1.2 - uτ.1.2)) := by ring
      rw [Nat.mul_mod_right, hr, Nat.mul_add_mod] at h1
      have hmod_i : ij.1.1 = p * (ij.1.1 / p) + ij.1.1 % p := (Nat.div_add_mod ij.1.1 p).symm
      have h2 : (ij.1.1 % p + 1 + (ij.1.2 - uτ.1.2)) % p = 0 := by
        have : ij.1.1 + 1 + (ij.1.2 - uτ.1.2) =
            p * (ij.1.1 / p) + (ij.1.1 % p + 1 + (ij.1.2 - uτ.1.2)) := by omega
        rw [this, Nat.mul_add_mod] at h1
        exact h1.symm
      have hlt_i : ij.1.1 % p < p := Nat.mod_lt ij.1.1 hp_pos
      have hdvd_p : p ∣ ij.1.1 % p + 1 + (ij.1.2 - uτ.1.2) := Nat.dvd_of_mod_eq_zero h2
      obtain ⟨q, hq⟩ := hdvd_p
      have hq1 : q = 1 := by
        have hpos : 0 < ij.1.1 % p + 1 + (ij.1.2 - uτ.1.2) := by omega
        have hlt2p : ij.1.1 % p + 1 + (ij.1.2 - uτ.1.2) < 2 * p := by omega
        nlinarith
      subst hq1
      omega
    have ha0_le : p - 1 - ij.1.1 % p ≤ ij.1.2 := by omega
    simp only [monoShift, ha0_le, ↓reduceIte, Option.some.injEq]
    apply Prod.ext
    · have h1 : p * (uτ.1.1 + 1) =
          p * ((p - 1 - ij.1.1 % p) * B + ij.1.1 / p + 1) := by
        have hdm := Nat.div_add_mod ij.1.1 p
        have hlt_i : ij.1.1 % p < p := Nat.mod_lt ij.1.1 hp_pos
        rw [hmod] at hsum
        have hexp : ij.1.1 + 1 + (p - 1 - ij.1.1 % p) * (p * B + 1) =
            p * (ij.1.1 / p) + (p - 1 - ij.1.1 % p) * (p * B) +
              (ij.1.1 % p + 1 + (p - 1 - ij.1.1 % p)) := by
          have : (p - 1 - ij.1.1 % p) * (p * B + 1) =
              (p - 1 - ij.1.1 % p) * (p * B) + (p - 1 - ij.1.1 % p) := by ring
          omega
        have hrhs : p * ((p - 1 - ij.1.1 % p) * B + ij.1.1 / p + 1) =
            p * (ij.1.1 / p) + (p - 1 - ij.1.1 % p) * (p * B) + p := by ring
        omega
      have := Nat.eq_of_mul_eq_mul_left hp_pos h1
      omega
    · omega
  · rfl

/-- Column vanishing of an `r`-fold monomial product matrix whenever
`monoShiftIter p B r ij.1 ≠ some uτ.1`. -/
lemma prodStepMatrix_monomial_col_zero {k : Type*} [Semiring k]
    {p B n : ℕ} (hp2 : 2 ≤ p) (hnp : n ≤ p) :
    ∀ (r : ℕ) (As : Fin r → ℕ → ℕ → k[X]),
      (∀ s τ j m, τ ≤ j → j < n → m ≠ (j - τ) * (p * B + 1) → (As s τ j).coeff m = 0) →
      ∀ uτ ij : triIdxFinset B n, monoShiftIter p B r ij.1 ≠ some uτ.1 →
        prodStepMatrix p B n r As uτ ij = 0
  | 0, _, _, uτ, ij, hne => by
    rw [prodStepMatrix_zero, Matrix.one_apply]
    split_ifs with h
    · subst h; simp [monoShiftIter] at hne
    · rfl
  | r + 1, As, hmono, uτ, ij, hne => by
    rw [prodStepMatrix_succ_right, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun mid _ ↦ ?_
    by_cases hmid : monoShift p B ij.1 = some mid.1
    · have hne' : monoShiftIter p B r mid.1 ≠ some uτ.1 := by
        intro heq
        apply hne
        simp [monoShiftIter, hmid, heq]
      rw [prodStepMatrix_monomial_col_zero hp2 hnp r (fun s ↦ As s.castSucc)
        (fun s ↦ hmono s.castSucc) uτ mid hne', zero_mul]
    · rw [stepMatrix_monomial_eq_zero_of_ne_monoShift hp2 hnp (hmono (Fin.last r)) hmid, mul_zero]

/-- Rank upper bound for an `r`-fold monomial product matrix:
`rank ≤ (monoSurvFinset p k0 n r).card = k0 * Nat.choose (n + r + 1) (r + 2)`. -/
theorem rank_prodStepMatrix_monomial_le {k : Type*} [Field k]
    {p k0 n r : ℕ} (hp2 : 2 ≤ p) (hnp : n ≤ p)
    (As : Fin r → ℕ → ℕ → k[X])
    (hmono : ∀ s τ j m, τ ≤ j → j < n →
      m ≠ (j - τ) * (p * (k0 * p ^ r) + 1) → (As s τ j).coeff m = 0) :
    (prodStepMatrix p (k0 * p ^ r) n r As).rank ≤
      k0 * Nat.choose (n + r + 1) (r + 2) := by
  classical
  set B := k0 * p ^ r
  set M := prodStepMatrix p B n r As
  set S : Finset (triIdxFinset B n) :=
    Finset.univ.filter fun ij : triIdxFinset B n ↦ ij.1 ∈ monoSurvFinset p k0 n r
  have hzero_col : ∀ uτ ij : triIdxFinset B n, ij ∉ S → M uτ ij = 0 := by
    intro uτ ij hnot
    refine prodStepMatrix_monomial_col_zero hp2 hnp r As hmono uτ ij ?_
    intro hsome
    apply hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [monoSurvFinset, Finset.mem_filter]
    refine ⟨ij.2, digitCompSum_le_of_monoShiftIter_ne_none hp2 r B ij.1 ?_ ?_⟩
    · exact dvd_mul_of_dvd_right (dvd_mul_left (p ^ r) k0) p
    · rw [hsome]; exact Option.some_ne_none _
  let fS : (S → k) →ₗ[k] (triIdxFinset B n → k) :=
    { toFun := fun v uτ ↦ ∑ x : S, M uτ x.1 * v x
      map_add' := fun u v ↦ by
        ext uτ; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext uτ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring }
  have hrange : LinearMap.range M.mulVecLin ≤ LinearMap.range fS := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun x ↦ v x.1, ?_⟩
    ext uτ
    simp only [fS, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct]
    rw [Finset.sum_coe_sort S (fun ij ↦ M uτ ij * v ij)]
    exact Finset.sum_subset (Finset.subset_univ S) fun ij _ hnot ↦ by
      rw [hzero_col uτ ij hnot, zero_mul]
  have hcard_S : S.card ≤ (monoSurvFinset p k0 n r).card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  calc M.rank = Module.finrank k (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank k (LinearMap.range fS) := Submodule.finrank_mono hrange
    _ ≤ Module.finrank k (S → k) := LinearMap.finrank_range_le fS
    _ = Fintype.card S := Module.finrank_pi k
    _ = S.card := Fintype.card_coe S
    _ ≤ (monoSurvFinset p k0 n r).card := hcard_S
    _ = k0 * Nat.choose (n + r + 1) (r + 2) := card_monoSurvFinset hp2 r hnp

/-- Monomial vanishing for `r = h` (at `B = p ^ (h - 1)` and `n = p - 1`, `h ≥ 1`):
`prodStepMatrix p (p ^ (h - 1)) (p - 1) h As = 0`. -/
theorem prodStepMatrix_monomial_eq_zero_of_eq_height {k : Type*} [Semiring k]
    {p h : ℕ} (hp2 : 2 ≤ p) (hh : 1 ≤ h)
    (As : Fin h → ℕ → ℕ → k[X])
    (hmono : ∀ s τ j m, τ ≤ j → j < p - 1 →
      m ≠ (j - τ) * (p * p ^ (h - 1) + 1) → (As s τ j).coeff m = 0) :
    prodStepMatrix p (p ^ (h - 1)) (p - 1) h As = 0 := by
  ext uτ ij
  simp only [Matrix.zero_apply]
  refine prodStepMatrix_monomial_col_zero hp2 (Nat.sub_le p 1) h As hmono uτ ij ?_
  intro hsome
  have hle := digitCompSum_le_of_monoShiftIter_ne_none hp2 h (p ^ (h - 1)) ij.1
    (by
      have : p * p ^ (h - 1) = p ^ h := by
        rw [← pow_succ', Nat.sub_add_cancel hh]
      rw [this])
    (by rw [hsome]; exact Option.some_ne_none _)
  have hij_m := mem_triIdxFinset_iff.mp ij.2
  have hterm : p - 1 - (ij.1.1 / p ^ (h - 1)) % p ≤ digitCompSum p h ij.1.1 := by
    unfold digitCompSum
    exact Finset.single_le_sum (f := fun s ↦ p - 1 - (ij.1.1 / p ^ s) % p)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hdiv_lt : ij.1.1 / p ^ (h - 1) < p - 1 - ij.1.2 :=
    (Nat.div_lt_iff_lt_mul (pow_pos (by omega) (h - 1))).mpr hij_m.2
  have hdiv_lt_p : ij.1.1 / p ^ (h - 1) < p := by omega
  rw [Nat.mod_eq_of_lt hdiv_lt_p] at hterm
  omega

/-- Entrywise ring-homomorphism action on `stepMatrix` corresponds to mapping the polynomial
family coefficientwise. -/
lemma stepMatrix_map {k : Type*} [Semiring k] (p B n : ℕ)
    (A : ℕ → ℕ → k[X]) (σ : k →+* k) :
    (stepMatrix p B n A).map σ = stepMatrix p B n (fun τ j ↦ (A τ j).map σ) := by
  ext uτ ij
  simp only [Matrix.map_apply, stepMatrix_apply]
  split_ifs
  · exact (Polynomial.coeff_map σ _).symm
  · exact map_zero σ

/-- Entrywise ring-homomorphism action on `prodStepMatrix`. -/
lemma prodStepMatrix_map {k : Type*} [Semiring k] (p B n : ℕ) (σ : k →+* k) :
    ∀ (r : ℕ) (As : Fin r → ℕ → ℕ → k[X]),
      (prodStepMatrix p B n r As).map σ =
        prodStepMatrix p B n r (fun s τ j ↦ (As s τ j).map σ)
  | 0, _ => by
    rw [prodStepMatrix_zero, prodStepMatrix_zero]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · exact map_one σ
    · exact map_zero σ
  | r + 1, As => by
    rw [prodStepMatrix_succ, prodStepMatrix_succ, Matrix.map_mul,
      stepMatrix_map, prodStepMatrix_map p B n σ r]

/-- Iterated semilinear matrix product `M (r + 1) = M 1 * (M r).map σ`, reindexed along
`e : ι ≃ triIdxFinset B n`, coincides with `prodStepMatrix` for the `σ`-twisted polynomial
sequence `s ↦ (A₀ τ j).map (σ ^ s.1)`. -/
theorem reindex_iterated_map_mul_eq_prodStepMatrix {k : Type*} [Semiring k]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p B n : ℕ} (e : ι ≃ triIdxFinset B n) (σ : k ≃+* k)
    (M : ℕ → Matrix ι ι k) (hM0 : M 0 = 1)
    (hMsucc : ∀ r, M (r + 1) = M 1 * (M r).map σ)
    (A₀ : ℕ → ℕ → k[X])
    (hM1 : Matrix.reindex e e (M 1) = stepMatrix p B n A₀) :
    ∀ r : ℕ,
      Matrix.reindex e e (M r) =
        prodStepMatrix p B n r (fun s τ j ↦ (A₀ τ j).map (σ ^ s.1 : k ≃+* k).toRingHom)
  | 0 => by
    rw [hM0, prodStepMatrix_zero]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq]
  | r + 1 => by
    rw [hMsucc r, prodStepMatrix_succ]
    have hmul : Matrix.reindex e e (M 1 * (M r).map σ) =
        Matrix.reindex e e (M 1) * (Matrix.reindex e e (M r)).map σ.toRingHom := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply]
      exact (Equiv.sum_comp e.symm (fun x ↦ M 1 (e.symm i) x * σ (M r x (e.symm j)))).symm
    rw [hmul, hM1, reindex_iterated_map_mul_eq_prodStepMatrix e σ M hM0 hMsucc A₀ hM1 r,
      prodStepMatrix_map]
    congr 1
    · congr 1
      funext τ j
      have h1 : ((1 : k ≃+* k) : k →+* k) = RingHom.id k := rfl
      simp [pow_zero, h1]
    · congr 1
      funext s τ j
      rw [Polynomial.map_map]
      congr 1
      ext c
      simp [pow_succ']

/-- Reindexing a square matrix by an equivalence preserves its rank. -/
theorem rank_reindex_eq {k : Type*} [Field k]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι k) :
    (Matrix.reindex e e M).rank = M.rank := by
  let L : (ι → k) ≃ₗ[k] (κ → k) := LinearEquiv.funCongrLeft k k e.symm
  have hcomp : (Matrix.reindex e e M).mulVecLin =
      (L.toLinearMap.comp M.mulVecLin).comp L.symm.toLinearMap := by
    ext v j
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      L, LinearEquiv.funCongrLeft_apply, LinearEquiv.funCongrLeft_symm, Equiv.symm_symm,
      LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    simpa [Equiv.apply_symm_apply] using
      Equiv.sum_comp e.symm (fun x ↦ M (e.symm j) x * v (e x))
  change Module.finrank k (LinearMap.range (Matrix.reindex e e M).mulVecLin) =
    Module.finrank k (LinearMap.range M.mulVecLin)
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range L.symm),
    LinearMap.range_comp, LinearEquiv.finrank_map_eq]

/-- Validity of a `σ`-mapped scaled power family `(C (c τ j) * f ^ (j - τ)).map σ` when `c τ j ≠ 0`
for `τ ≤ j < n` and `f.natDegree = D ≥ 1`. -/
lemma hasStepPolyDegree_scale_pow_map {k : Type*} [Field k]
    {D n : ℕ} (hD : 1 ≤ D) (σ : k ≃+* k) (f : k[X]) (hdeg : f.natDegree = D)
    (c : ℕ → ℕ → k) (hc : ∀ τ j, τ ≤ j → j < n → c τ j ≠ 0) :
    HasStepPolyDegree D n
      (fun τ j ↦ (Polynomial.C (c τ j) * f ^ (j - τ)).map σ.toRingHom) := by
  rw [hasStepPolyDegree_iff]
  intro τ j hτj hjn
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hpow_deg : (f ^ (j - τ)).natDegree = (j - τ) * D := by
    rw [Polynomial.natDegree_pow, hdeg]
  constructor
  · rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hcoeff_ne : (f ^ (j - τ)).coeff ((j - τ) * D) ≠ 0 := by
      rw [← hpow_deg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
      exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
    exact (map_ne_zero_iff σ.toRingHom σ.injective).mpr (mul_ne_zero (hc τ j hτj hjn) hcoeff_ne)
  · intro m hm
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (f ^ (j - τ)).natDegree < m),
      mul_zero, map_zero]

/-- Monomial support condition for `(C (c τ j) * (X ^ D) ^ (j - τ)).map σ`: every coefficient away
from degree `(j - τ) * D` vanishes. -/
lemma coeff_scale_X_pow_map_eq_zero {k : Type*} [Semiring k]
    (D : ℕ) (σ : k →+* k) (c : ℕ → ℕ → k) (τ j m : ℕ) (hm : m ≠ (j - τ) * D) :
    ((Polynomial.C (c τ j) * ((Polynomial.X : k[X]) ^ D) ^ (j - τ)).map σ).coeff m = 0 := by
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, ← pow_mul, mul_comm D (j - τ),
    Polynomial.coeff_X_pow]
  split_ifs
  · omega
  · rw [mul_zero, map_zero]

/-- Combined rank-comparison (`r < h`) and vanishing (`r = h`) theorem for `σ`-iterated matrix
families matching `stepMatrix` at `B = p ^ (h - 1)`, `n = p - 1`, `D = p ^ h + 1`. -/
theorem rank_monomial_iterated_le_and_eq_zero {k : Type*} [Field k]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {p h : ℕ} (hp2 : 2 ≤ p) (hh : 1 ≤ h) (σ : k ≃+* k)
    (e₁ : ι₁ ≃ triIdxFinset (p ^ (h - 1)) (p - 1))
    (e₂ : ι₂ ≃ triIdxFinset (p ^ (h - 1)) (p - 1))
    (M₁ : ℕ → Matrix ι₁ ι₁ k) (hM₁0 : M₁ 0 = 1)
    (hM₁succ : ∀ r, M₁ (r + 1) = M₁ 1 * (M₁ r).map σ)
    (M₂ : ℕ → Matrix ι₂ ι₂ k) (hM₂0 : M₂ 0 = 1)
    (hM₂succ : ∀ r, M₂ (r + 1) = M₂ 1 * (M₂ r).map σ)
    (f : k[X]) (hdeg : f.natDegree = p ^ h + 1)
    (c : ℕ → ℕ → k) (hc : ∀ τ j, τ ≤ j → j < p - 1 → c τ j ≠ 0)
    (hM₁1 : Matrix.reindex e₁ e₁ (M₁ 1) =
      stepMatrix p (p ^ (h - 1)) (p - 1)
        (fun τ j ↦ (Polynomial.C (c τ j) * ((Polynomial.X : k[X]) ^ (p ^ h + 1)) ^ (j - τ)).map
          σ.toRingHom))
    (hM₂1 : Matrix.reindex e₂ e₂ (M₂ 1) =
      stepMatrix p (p ^ (h - 1)) (p - 1)
        (fun τ j ↦ (Polynomial.C (c τ j) * f ^ (j - τ)).map σ.toRingHom)) :
    (∀ r < h, (M₁ r).rank ≤ (M₂ r).rank) ∧ M₁ h = 0 := by
  have hph : p * p ^ (h - 1) = p ^ h := by rw [← pow_succ', Nat.sub_add_cancel hh]
  have hD : p * p ^ (h - 1) + 1 = p ^ h + 1 := by rw [hph]
  have hM₁_eq := reindex_iterated_map_mul_eq_prodStepMatrix e₁ σ M₁ hM₁0 hM₁succ _ hM₁1
  have hM₂_eq := reindex_iterated_map_mul_eq_prodStepMatrix e₂ σ M₂ hM₂0 hM₂succ _ hM₂1
  have hmono_fn : ∀ (r : ℕ) (s : Fin r) (τ j m : ℕ),
      m ≠ (j - τ) * (p * p ^ (h - 1) + 1) →
        (((Polynomial.C (c τ j) * ((Polynomial.X : k[X]) ^ (p ^ h + 1)) ^ (j - τ)).map
          σ.toRingHom).map (σ ^ s.1 : k ≃+* k).toRingHom).coeff m = 0 := by
    intro r s τ j m hm
    rw [Polynomial.map_map]
    exact coeff_scale_X_pow_map_eq_zero (p ^ h + 1) _ c τ j m (hD ▸ hm)
  constructor
  · intro r hrh
    set k0 := p ^ (h - 1 - r)
    have hk0_pos : 1 ≤ k0 := Nat.one_le_pow _ _ (by omega)
    have hB_eq : k0 * p ^ r = p ^ (h - 1) := by
      dsimp only [k0]
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [← rank_reindex_eq e₁ (M₁ r), ← rank_reindex_eq e₂ (M₂ r), hM₁_eq r, hM₂_eq r]
    have hle_m : (prodStepMatrix p (p ^ (h - 1)) (p - 1) r
        (fun s τ j ↦ ((Polynomial.C (c τ j) *
          ((Polynomial.X : k[X]) ^ (p ^ h + 1)) ^ (j - τ)).map σ.toRingHom).map
          (σ ^ s.1 : k ≃+* k).toRingHom)).rank ≤
        k0 * Nat.choose ((p - 1) + r + 1) (r + 2) := by
      rw [← hB_eq]
      exact rank_prodStepMatrix_monomial_le hp2 (Nat.sub_le p 1) _
        (fun s τ j m _ _ hm ↦ hmono_fn r s τ j m (hB_eq ▸ hm))
    have hge_f : k0 * Nat.choose ((p - 1) + r + 1) (r + 2) ≤
        (prodStepMatrix p (p ^ (h - 1)) (p - 1) r
          (fun s τ j ↦ ((Polynomial.C (c τ j) * f ^ (j - τ)).map σ.toRingHom).map
            (σ ^ s.1 : k ≃+* k).toRingHom)).rank := by
      rw [← hB_eq]
      refine rank_prodStepMatrix_ge hp2 r (by omega) (by omega) _ fun s ↦ ?_
      have hcomp : ∀ τ j, ((Polynomial.C (c τ j) * f ^ (j - τ)).map σ.toRingHom).map
          (σ ^ s.1 : k ≃+* k).toRingHom =
          (Polynomial.C (c τ j) * f ^ (j - τ)).map (σ ^ (s.1 + 1) : k ≃+* k).toRingHom := by
        intro τ j
        rw [Polynomial.map_map]
        congr 1
      simp_rw [hcomp]
      exact hasStepPolyDegree_scale_pow_map (by omega) (σ ^ (s.1 + 1)) f
        (by rw [hdeg, ← hD, hB_eq]) c hc
    exact hle_m.trans hge_f
  · have hzero_re : Matrix.reindex e₁ e₁ (M₁ h) = 0 := by
      rw [hM₁_eq h]
      exact prodStepMatrix_monomial_eq_zero_of_eq_height hp2 hh _
        (fun s τ j m _ _ hm ↦ hmono_fn h s τ j m hm)
    ext i j
    have hij := congr_fun (congr_fun hzero_re (e₁ i)) (e₁ j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hij

end PaperLib.FunctionField.GroenMatrix
