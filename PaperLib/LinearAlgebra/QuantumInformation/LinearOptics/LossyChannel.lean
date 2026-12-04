/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.LinearOptics.KrausTraceNorm

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Pure-Loss Bosonic Quantum Channels on Truncated Fock Spaces

This module constructs single-mode and multi-mode pure-loss Kraus operators and quantum channels on
truncated bosonic Fock spaces (`PaperLib.LinearOptics.singleLossKraus`,
`PaperLib.LinearOptics.singleLossChannel`, `PaperLib.LinearOptics.nonuniformLossKraus`,
`PaperLib.LinearOptics.nonuniformLossChannel`, `PaperLib.LinearOptics.singleModeLossChannel`),
establishes Kraus completeness, CPTP preservation, trace-norm and Born total-variation
contractivity, exact multiplicative semigroup composition, pairwise single-mode commutation, and
ordered single-mode factorization.

## Main declarations

* `PaperLib.LinearOptics.singleLossKraus`, `PaperLib.LinearOptics.singleLossKraus_def`,
  `PaperLib.LinearOptics.singleLossKraus_apply`,
  `PaperLib.LinearOptics.sum_conjTranspose_mul_singleLossKraus`,
  `PaperLib.LinearOptics.singleLossChannel`, `PaperLib.LinearOptics.singleLossChannel_def`,
  `PaperLib.LinearOptics.singleLossChannel_eq_krausChannel`,
  `PaperLib.LinearOptics.trace_singleLossChannel`,
  `PaperLib.LinearOptics.posSemidef_singleLossChannel`,
  `PaperLib.LinearOptics.isDensityMatrix_singleLossChannel`,
  `PaperLib.LinearOptics.traceNorm_singleLossChannel_le`,
  `PaperLib.LinearOptics.statisticalDistance_diagPMF_singleLossChannel_le`,
  `PaperLib.LinearOptics.singleLossChannel_one`, `PaperLib.LinearOptics.singleLossChannel_comp`:
  single-mode pure-loss Kraus operators, CPTP properties, and semigroup composition.
* `PaperLib.LinearOptics.nonuniformLossKraus`, `PaperLib.LinearOptics.nonuniformLossKraus_def`,
  `PaperLib.LinearOptics.nonuniformLossKraus_apply`,
  `PaperLib.LinearOptics.sum_conjTranspose_mul_nonuniformLossKraus`,
  `PaperLib.LinearOptics.nonuniformLossChannel`, `PaperLib.LinearOptics.nonuniformLossChannel_def`,
  `PaperLib.LinearOptics.nonuniformLossChannel_eq_krausChannel`,
  `PaperLib.LinearOptics.trace_nonuniformLossChannel`,
  `PaperLib.LinearOptics.posSemidef_nonuniformLossChannel`,
  `PaperLib.LinearOptics.isDensityMatrix_nonuniformLossChannel`,
  `PaperLib.LinearOptics.traceNorm_nonuniformLossChannel_le`,
  `PaperLib.LinearOptics.statisticalDistance_diagPMF_nonuniformLossChannel_le`,
  `PaperLib.LinearOptics.nonuniformLossChannel_one`,
  `PaperLib.LinearOptics.nonuniformLossChannel_comp`: multi-mode nonuniform pure-loss Kraus
  operators and semigroup composition.
* `PaperLib.LinearOptics.singleModeLossKraus`, `PaperLib.LinearOptics.singleModeLossChannel`,
  `PaperLib.LinearOptics.singleModeLossChannel_eq_nonuniformLossChannel`,
  `PaperLib.LinearOptics.singleModeLossChannel_one`,
  `PaperLib.LinearOptics.singleModeLossChannel_comp_self`,
  `PaperLib.LinearOptics.nonuniformLossChannel_comp_singleModeLossChannel`,
  `PaperLib.LinearOptics.singleModeLossChannel_comp_nonuniformLossChannel`,
  `PaperLib.LinearOptics.commute_singleModeLossChannel`,
  `PaperLib.LinearOptics.nonuniformLossChannel_eq_foldr_singleModeLossChannel`,
  `PaperLib.LinearOptics.nonuniformLossChannel_eq_foldl_singleModeLossChannel`: single-mode embedded
  channels, pairwise commutation, and multi-mode factorization.
-/

public section

open scoped ComplexOrder Matrix

namespace PaperLib.LinearOptics


section SingleModeLoss

private noncomputable def singleLossCore (t : ℝ) (a' b a : ℕ) : ℝ :=
  if a' + b = a then Real.sqrt (Nat.choose a b : ℝ) * (Real.sqrt t) ^ a' else 0

private noncomputable def singleLossEntry (t : ℝ) (a' b a : ℕ) : ℂ :=
  if a' + b = a then
    ((Real.sqrt (Nat.choose a b : ℝ) * (Real.sqrt t) ^ a' * (Real.sqrt (1 - t)) ^ b : ℝ) : ℂ)
  else 0

private lemma singleLossEntry_eq_core (t : ℝ) (a' b a : ℕ) :
    singleLossEntry t a' b a = ((singleLossCore t a' b a * (Real.sqrt (1 - t)) ^ b : ℝ) : ℂ) := by
  dsimp only [singleLossEntry, singleLossCore]; split_ifs <;> simp

private lemma sq_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (Real.sqrt x) ^ n * (Real.sqrt x) ^ n = x ^ n := by
  calc (Real.sqrt x) ^ n * (Real.sqrt x) ^ n
      = (Real.sqrt x * Real.sqrt x) ^ n := (mul_pow _ _ _).symm
    _ = x ^ n := by rw [Real.mul_self_sqrt hx]

private lemma sum_binomial_prob (t : ℝ) (a : ℕ) :
    ∑ b ∈ Finset.range (a + 1), (Nat.choose a b : ℝ) * t ^ (a - b) * (1 - t) ^ b = 1 := by
  have h := (Commute.add_pow (Commute.all (1 - t) t) a).symm
  rw [sub_add_cancel, one_pow] at h
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans h
  ring

private lemma singleLossEntry_mul_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {a' b a : ℕ} (h : a' + b = a) :
    star (singleLossEntry t a' b a) * singleLossEntry t a' b a =
      (((Nat.choose a b : ℝ) * t ^ a' * (1 - t) ^ b : ℝ) : ℂ) := by
  simp only [singleLossEntry, h, ↓reduceIte, RCLike.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  calc (Real.sqrt (Nat.choose a b : ℝ) * (Real.sqrt t) ^ a' * (Real.sqrt (1 - t)) ^ b) *
        (Real.sqrt (Nat.choose a b : ℝ) * (Real.sqrt t) ^ a' * (Real.sqrt (1 - t)) ^ b)
      = (Real.sqrt (Nat.choose a b : ℝ) * Real.sqrt (Nat.choose a b : ℝ)) *
          ((Real.sqrt t) ^ a' * (Real.sqrt t) ^ a') *
          ((Real.sqrt (1 - t)) ^ b * (Real.sqrt (1 - t)) ^ b) := by ring
    _ = (Nat.choose a b : ℝ) * t ^ a' * (1 - t) ^ b := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _), sq_sqrt_pow ht0,
          sq_sqrt_pow (sub_nonneg.mpr ht1)]

private lemma sum_singleLossEntry_completeness {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {M a₁ a₂ : ℕ} (ha₁ : a₁ ≤ M) :
    ∑ b ∈ Finset.range (M + 1), ∑ a' ∈ Finset.range (M + 1),
      star (singleLossEntry t a' b a₁) * singleLossEntry t a' b a₂ =
      if a₁ = a₂ then 1 else 0 := by
  by_cases ha : a₁ = a₂
  · subst ha; simp only [↓reduceIte]
    have hinner : ∀ b ∈ Finset.range (M + 1),
        (∑ a' ∈ Finset.range (M + 1),
          star (singleLossEntry t a' b a₁) * singleLossEntry t a' b a₁) =
          (((Nat.choose a₁ b : ℝ) * t ^ (a₁ - b) * (1 - t) ^ b : ℝ) : ℂ) := by
      intro b _
      by_cases hb : b ≤ a₁
      · rw [Finset.sum_eq_single (a₁ - b)]
        · exact singleLossEntry_mul_self ht0 ht1 (Nat.sub_add_cancel hb)
        · intro a' _ ha'; simp [singleLossEntry, show a' + b ≠ a₁ from fun h ↦ ha' (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · push Not at hb
        rw [Nat.choose_eq_zero_of_lt hb, Nat.cast_zero, zero_mul, zero_mul, Complex.ofReal_zero]
        exact Finset.sum_eq_zero fun a' _ ↦
          by simp [singleLossEntry, show a' + b ≠ a₁ from fun h ↦ by omega]
    rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum,
      ← Finset.sum_subset (Finset.range_mono (by omega : a₁ + 1 ≤ M + 1))]
    · rw [sum_binomial_prob, Complex.ofReal_one]
    · intro b _ hb; simp [Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hb))]
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
    dsimp only [singleLossEntry]; split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) ha
    · simp
    · simp
    · simp

private noncomputable def singleLossCompKernel (t₂ t₁ : ℝ) (b₂ b₁ a'' a : ℕ) : ℂ :=
  if a'' + b₂ + b₁ = a then
    singleLossEntry t₂ a'' b₂ (a'' + b₂) * singleLossEntry t₁ (a'' + b₂) b₁ a
  else 0

private lemma singleLossCompKernel_eq {t₂ t₁ : ℝ} (ht10 : 0 ≤ t₁) (_ht20 : 0 ≤ t₂)
    (b₂ b₁ a'' a : ℕ) :
    singleLossCompKernel t₂ t₁ b₂ b₁ a'' a =
      ((Real.sqrt (Nat.choose (b₁ + b₂) b₁ : ℝ) * (Real.sqrt (1 - t₁)) ^ b₁ *
          (Real.sqrt (t₁ * (1 - t₂))) ^ b₂ *
          singleLossCore (t₁ * t₂) a'' (b₁ + b₂) a : ℝ) : ℂ) := by
  dsimp only [singleLossCompKernel, singleLossEntry, singleLossCore]
  by_cases h : a'' + b₂ + b₁ = a
  · have h' : a'' + (b₁ + b₂) = a := by omega
    simp only [h, h', ↓reduceIte, ← Complex.ofReal_mul]; congr 1
    have hch : Nat.choose (a'' + b₂) b₂ * Nat.choose a b₁ =
        Nat.choose (b₁ + b₂) b₁ * Nat.choose a (b₁ + b₂) := by
      have hm : Nat.choose a (b₁ + b₂) * Nat.choose (b₁ + b₂) b₁ =
          Nat.choose a b₁ * Nat.choose (a - b₁) (b₁ + b₂ - b₁) := Nat.choose_mul (by omega)
      have ha1 : a - b₁ = a'' + b₂ := by omega
      have ha2 : b₁ + b₂ - b₁ = b₂ := by omega
      rw [ha1, ha2] at hm; linarith
    have hsqrt_ch : Real.sqrt (Nat.choose (a'' + b₂) b₂ : ℝ) * Real.sqrt (Nat.choose a b₁ : ℝ) =
        Real.sqrt (Nat.choose (b₁ + b₂) b₁ : ℝ) * Real.sqrt (Nat.choose a (b₁ + b₂) : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _),
        ← Nat.cast_mul, ← Nat.cast_mul, hch]
    have hsqrt_t : (Real.sqrt t₂) ^ a'' * (Real.sqrt t₁) ^ (a'' + b₂) =
        (Real.sqrt t₁) ^ b₂ * (Real.sqrt (t₁ * t₂)) ^ a'' := by
      rw [Real.sqrt_mul ht10, mul_pow, pow_add]; ring
    have hsqrt_loss2 : (Real.sqrt t₁) ^ b₂ * (Real.sqrt (1 - t₂)) ^ b₂ =
        (Real.sqrt (t₁ * (1 - t₂))) ^ b₂ := by rw [← mul_pow, Real.sqrt_mul ht10]
    calc (Real.sqrt (Nat.choose (a'' + b₂) b₂ : ℝ) * (Real.sqrt t₂) ^ a'' *
            (Real.sqrt (1 - t₂)) ^ b₂) *
          (Real.sqrt (Nat.choose a b₁ : ℝ) * (Real.sqrt t₁) ^ (a'' + b₂) *
            (Real.sqrt (1 - t₁)) ^ b₁)
        = (Real.sqrt (Nat.choose (a'' + b₂) b₂ : ℝ) * Real.sqrt (Nat.choose a b₁ : ℝ)) *
            ((Real.sqrt t₂) ^ a'' * (Real.sqrt t₁) ^ (a'' + b₂)) *
            (Real.sqrt (1 - t₁)) ^ b₁ * (Real.sqrt (1 - t₂)) ^ b₂ := by ring
      _ = Real.sqrt (Nat.choose (b₁ + b₂) b₁ : ℝ) * (Real.sqrt (1 - t₁)) ^ b₁ *
            (Real.sqrt (t₁ * (1 - t₂))) ^ b₂ *
            (Real.sqrt (Nat.choose a (b₁ + b₂) : ℝ) * (Real.sqrt (t₁ * t₂)) ^ a'') := by
          rw [hsqrt_ch, hsqrt_t, ← hsqrt_loss2]; ring
  · simp [h, show a'' + (b₁ + b₂) ≠ a by omega]

private lemma sum_singleLossCompKernel_mul_star {t₂ t₁ : ℝ} (ht10 : 0 ≤ t₁) (ht11 : t₁ ≤ 1)
    (ht20 : 0 ≤ t₂) (ht21 : t₂ ≤ 1) (b a''₁ a''₂ a₁ a₂ : ℕ) :
    ∑ b₁ : Fin (b + 1),
      singleLossCompKernel t₂ t₁ (b - (b₁ : ℕ)) (b₁ : ℕ) a''₁ a₁ *
        star (singleLossCompKernel t₂ t₁ (b - (b₁ : ℕ)) (b₁ : ℕ) a''₂ a₂) =
      singleLossEntry (t₁ * t₂) a''₁ b a₁ * star (singleLossEntry (t₁ * t₂) a''₂ b a₂) := by
  have hterm : ∀ b₁ : Fin (b + 1),
      singleLossCompKernel t₂ t₁ (b - (b₁ : ℕ)) (b₁ : ℕ) a''₁ a₁ *
        star (singleLossCompKernel t₂ t₁ (b - (b₁ : ℕ)) (b₁ : ℕ) a''₂ a₂) =
        (((Nat.choose b b₁ : ℝ) * (1 - t₁) ^ (b₁ : ℕ) * (t₁ * (1 - t₂)) ^ (b - (b₁ : ℕ)) *
            (singleLossCore (t₁ * t₂) a''₁ b a₁ *
              singleLossCore (t₁ * t₂) a''₂ b a₂) : ℝ) : ℂ) := by
    intro b₁
    have hb₁ : (b₁ : ℕ) + (b - (b₁ : ℕ)) = b := Nat.add_sub_of_le (Nat.le_of_lt_succ b₁.2)
    rw [singleLossCompKernel_eq ht10 ht20, singleLossCompKernel_eq ht10 ht20, hb₁,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 1
    calc (Real.sqrt (Nat.choose b b₁ : ℝ) * (Real.sqrt (1 - t₁)) ^ (b₁ : ℕ) *
            (Real.sqrt (t₁ * (1 - t₂))) ^ (b - (b₁ : ℕ)) *
            singleLossCore (t₁ * t₂) a''₁ b a₁) *
          (Real.sqrt (Nat.choose b b₁ : ℝ) * (Real.sqrt (1 - t₁)) ^ (b₁ : ℕ) *
            (Real.sqrt (t₁ * (1 - t₂))) ^ (b - (b₁ : ℕ)) *
            singleLossCore (t₁ * t₂) a''₂ b a₂)
        = (Real.sqrt (Nat.choose b b₁ : ℝ) * Real.sqrt (Nat.choose b b₁ : ℝ)) *
            ((Real.sqrt (1 - t₁)) ^ (b₁ : ℕ) * (Real.sqrt (1 - t₁)) ^ (b₁ : ℕ)) *
            ((Real.sqrt (t₁ * (1 - t₂))) ^ (b - (b₁ : ℕ)) *
              (Real.sqrt (t₁ * (1 - t₂))) ^ (b - (b₁ : ℕ))) *
            (singleLossCore (t₁ * t₂) a''₁ b a₁ * singleLossCore (t₁ * t₂) a''₂ b a₂) := by ring
      _ = (Nat.choose b b₁ : ℝ) * (1 - t₁) ^ (b₁ : ℕ) * (t₁ * (1 - t₂)) ^ (b - (b₁ : ℕ)) *
            (singleLossCore (t₁ * t₂) a''₁ b a₁ * singleLossCore (t₁ * t₂) a''₂ b a₂) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _), sq_sqrt_pow (sub_nonneg.mpr ht11),
            sq_sqrt_pow (mul_nonneg ht10 (sub_nonneg.mpr ht21))]
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_mul]
  have hfin : (∑ b₁ : Fin (b + 1),
      (Nat.choose b b₁ : ℝ) * (1 - t₁) ^ (b₁ : ℕ) * (t₁ * (1 - t₂)) ^ (b - (b₁ : ℕ))) =
      ∑ k ∈ Finset.range (b + 1),
        (Nat.choose b k : ℝ) * (1 - t₁) ^ k * (t₁ * (1 - t₂)) ^ (b - k) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      (Nat.choose b k : ℝ) * (1 - t₁) ^ k * (t₁ * (1 - t₂)) ^ (b - k)) (b + 1)
  have hbin : ∑ k ∈ Finset.range (b + 1),
      (Nat.choose b k : ℝ) * (1 - t₁) ^ k * (t₁ * (1 - t₂)) ^ (b - k) = (1 - t₁ * t₂) ^ b := by
    have h := (Commute.add_pow (Commute.all (1 - t₁) (t₁ * (1 - t₂))) b).symm
    have hsum_eq : (1 - t₁) + t₁ * (1 - t₂) = 1 - t₁ * t₂ := by ring
    rw [hsum_eq] at h
    trans ∑ k ∈ Finset.range (b + 1),
        (1 - t₁) ^ k * (t₁ * (1 - t₂)) ^ (b - k) * (Nat.choose b k : ℝ)
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · exact h
  rw [hfin, hbin, singleLossEntry_eq_core, singleLossEntry_eq_core, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 1
  have h12 : t₁ * t₂ ≤ 1 := by nlinarith
  rw [← sq_sqrt_pow (sub_nonneg.mpr h12) b]; ring

private lemma sum_singleLossCompKernel_fin_eq {t₂ t₁ : ℝ} (ht10 : 0 ≤ t₁) (ht11 : t₁ ≤ 1)
    (ht20 : 0 ≤ t₂) (ht21 : t₂ ≤ 1) (N : ℕ) (k''₁ k''₂ k₁ k₂ : Fin (N + 1)) :
    (∑ r₂ : Fin (N + 1), ∑ r₁ : Fin (N + 1),
      singleLossCompKernel t₂ t₁ r₂ r₁ k''₁ k₁ *
        star (singleLossCompKernel t₂ t₁ r₂ r₁ k''₂ k₂)) =
      ∑ r : Fin (N + 1),
        singleLossEntry (t₁ * t₂) k''₁ r k₁ * star (singleLossEntry (t₁ * t₂) k''₂ r k₂) := by
  by_cases hcond : (k''₁ : ℕ) ≤ (k₁ : ℕ) ∧ (k''₂ : ℕ) ≤ (k₂ : ℕ) ∧
      (k₁ : ℕ) - (k''₁ : ℕ) = (k₂ : ℕ) - (k''₂ : ℕ)
  · obtain ⟨hk1, hk2, hdiff⟩ := hcond
    let rVal : ℕ := (k₁ : ℕ) - (k''₁ : ℕ)
    let r₀ : Fin (N + 1) := ⟨rVal, by omega⟩
    have hrhs : (∑ r : Fin (N + 1),
        singleLossEntry (t₁ * t₂) k''₁ r k₁ * star (singleLossEntry (t₁ * t₂) k''₂ r k₂)) =
        singleLossEntry (t₁ * t₂) k''₁ rVal k₁ * star (singleLossEntry (t₁ * t₂) k''₂ rVal k₂) := by
      rw [Finset.sum_eq_single r₀]
      · intro r _ hr; simp [singleLossEntry, show (k''₁ : ℕ) + (r : ℕ) ≠ (k₁ : ℕ) from
          fun heq ↦ hr (Fin.ext (by simp [r₀, rVal]; omega))]
      · simp
    rw [hrhs, ← sum_singleLossCompKernel_mul_star ht10 ht11 ht20 ht21 rVal k''₁ k''₂ k₁ k₂]
    have hlhs_inner : ∀ r₂ : Fin (N + 1),
        (∑ r₁ : Fin (N + 1),
          singleLossCompKernel t₂ t₁ r₂ r₁ k''₁ k₁ *
            star (singleLossCompKernel t₂ t₁ r₂ r₁ k''₂ k₂)) =
          if (r₂ : ℕ) ≤ rVal then
            singleLossCompKernel t₂ t₁ r₂ (rVal - (r₂ : ℕ)) k''₁ k₁ *
              star (singleLossCompKernel t₂ t₁ r₂ (rVal - (r₂ : ℕ)) k''₂ k₂)
          else 0 := by
      intro r₂; split_ifs with hr₂
      · rw [Finset.sum_eq_single ⟨rVal - (r₂ : ℕ), by omega⟩]
        · intro r₁ _ hr₁
          simp [singleLossCompKernel,
            show (k''₁ : ℕ) + (r₂ : ℕ) + (r₁ : ℕ) ≠ (k₁ : ℕ) from
              fun heq ↦ hr₁ (Fin.ext (by simp [rVal]; omega))]
        · simp
      · exact Finset.sum_eq_zero fun r₁ _ ↦
          by simp [singleLossCompKernel, show (k''₁ : ℕ) + (r₂ : ℕ) + (r₁ : ℕ) ≠ (k₁ : ℕ) by omega]
    simp_rw [hlhs_inner]; rw [← Finset.sum_filter]
    refine (Finset.sum_nbij (fun b₁ : Fin (rVal + 1) ↦ (⟨rVal - (b₁ : ℕ), by omega⟩ : Fin (N + 1)))
      (fun _ _ ↦ by simp)
      (fun b₁ _ b₂ _ heq ↦ by
        have h1 := b₁.2; have h2 := b₂.2
        have hv : rVal - (b₁ : ℕ) = rVal - (b₂ : ℕ) := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun r₂ hr₂ ↦ ⟨⟨rVal - (r₂ : ℕ), by omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hr₂).2; simp; omega)⟩)
      (fun b₁ _ ↦ by have hb₁ : rVal - (rVal - (b₁ : ℕ)) = (b₁ : ℕ) := by have := b₁.2; omega
                     simp [hb₁])).symm
  · have hlhs0 : ∀ r₂ r₁ : Fin (N + 1),
        singleLossCompKernel t₂ t₁ r₂ r₁ k''₁ k₁ *
          star (singleLossCompKernel t₂ t₁ r₂ r₁ k''₂ k₂) = 0 := by
      intro r₂ r₁; dsimp only [singleLossCompKernel]
      split_ifs with h1 h2
      · exact absurd ⟨by omega, by omega, by omega⟩ hcond
      · simp
      · simp
      · simp
    have hrhs0 : ∀ r : Fin (N + 1),
        singleLossEntry (t₁ * t₂) k''₁ r k₁ * star (singleLossEntry (t₁ * t₂) k''₂ r k₂) = 0 := by
      intro r; dsimp only [singleLossEntry]
      split_ifs with h1 h2
      · exact absurd ⟨by omega, by omega, by omega⟩ hcond
      · simp
      · simp
      · simp
    simp only [hlhs0, hrhs0, Finset.sum_const_zero]

/-- Single-mode pure-loss Kraus operator $A_r(\eta)$ on truncated Fock space `Fin (N + 1)` with
matrix entry `(k', k) ↦ √(k choose r) (√η)^{k'} (√(1 - η))^r` when `k' + r = k` and `0` otherwise.
-/
noncomputable def singleLossKraus (η : ℝ) (N : ℕ) (r : Fin (N + 1)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun k' k : Fin (N + 1) ↦
    if (k' : ℕ) + (r : ℕ) = (k : ℕ) then
      ((Real.sqrt (Nat.choose k r : ℝ) * (Real.sqrt η) ^ (k' : ℕ) *
        (Real.sqrt (1 - η)) ^ (r : ℕ) : ℝ) : ℂ)
    else 0

theorem singleLossKraus_def (η : ℝ) (N : ℕ) (r : Fin (N + 1)) :
    singleLossKraus η N r = Matrix.of fun k' k : Fin (N + 1) ↦
      if (k' : ℕ) + (r : ℕ) = (k : ℕ) then
        ((Real.sqrt (Nat.choose k r : ℝ) * (Real.sqrt η) ^ (k' : ℕ) *
          (Real.sqrt (1 - η)) ^ (r : ℕ) : ℝ) : ℂ)
      else 0 := by rfl

@[simp, grind =]
theorem singleLossKraus_apply (η : ℝ) (N : ℕ) (r k' k : Fin (N + 1)) :
    singleLossKraus η N r k' k =
      if (k' : ℕ) + (r : ℕ) = (k : ℕ) then
        ((Real.sqrt (Nat.choose k r : ℝ) * (Real.sqrt η) ^ (k' : ℕ) *
          (Real.sqrt (1 - η)) ^ (r : ℕ) : ℝ) : ℂ)
      else 0 := by rfl

private lemma singleLossKraus_apply_eq_entry (η : ℝ) (N : ℕ) (r k' k : Fin (N + 1)) :
    singleLossKraus η N r k' k = singleLossEntry η k' r k := by rfl

/-- **Kraus completeness for single-mode pure loss**:
`∑ r : Fin (N + 1), (singleLossKraus η N r)ᴴ * singleLossKraus η N r = 1` for `0 ≤ η ≤ 1`. -/
theorem sum_conjTranspose_mul_singleLossKraus (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ) :
    ∑ r : Fin (N + 1), (singleLossKraus η N r)ᴴ * singleLossKraus η N r = 1 := by
  ext k₁ k₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    singleLossKraus_apply_eq_entry, Matrix.one_apply]
  have hsum : (∑ r : Fin (N + 1), ∑ k' : Fin (N + 1),
      star (singleLossEntry η k' r k₁) * singleLossEntry η k' r k₂) =
      ∑ r ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
        star (singleLossEntry η k' r k₁) * singleLossEntry η k' r k₂ := by
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ∑ k' : Fin (N + 1),
      star (singleLossEntry η k' r k₁) * singleLossEntry η k' r k₂)]
    exact Finset.sum_congr rfl fun r _ ↦
      Fin.sum_univ_eq_sum_range (fun k' : ℕ ↦
        star (singleLossEntry η k' r k₁) * singleLossEntry η k' r k₂) (N + 1)
  rw [hsum, sum_singleLossEntry_completeness h0 h1 (Nat.le_of_lt_succ k₁.2)]
  by_cases h : k₁ = k₂
  · subst h; simp
  · simp [h, show (k₁ : ℕ) ≠ (k₂ : ℕ) from fun heq ↦ h (Fin.ext heq)]

/-- Single-mode pure-loss quantum channel
`ρ ↦ ∑ r, singleLossKraus η N r * ρ * (singleLossKraus η N r)ᴴ`
on truncated Fock space `Fin (N + 1)`. -/
noncomputable def singleLossChannel (η : ℝ) (N : ℕ)
    (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ∑ r : Fin (N + 1), singleLossKraus η N r * ρ * (singleLossKraus η N r)ᴴ

theorem singleLossChannel_def (η : ℝ) (N : ℕ) (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    singleLossChannel η N ρ =
      ∑ r : Fin (N + 1), singleLossKraus η N r * ρ * (singleLossKraus η N r)ᴴ := by rfl

theorem singleLossChannel_eq_krausChannel (η : ℝ) (N : ℕ)
    (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    singleLossChannel η N ρ = Matrix.krausChannel (singleLossKraus η N) ρ := by rfl

/-- Trace preservation of `singleLossChannel` for `0 ≤ η ≤ 1`. -/
theorem trace_singleLossChannel (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ)
    (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (singleLossChannel η N ρ).trace = ρ.trace := by
  rw [singleLossChannel_eq_krausChannel]
  exact (Matrix.isQuantumChannel_krausChannel
    (sum_conjTranspose_mul_singleLossKraus η h0 h1 N)).isTracePreservingMap ρ

/-- `singleLossChannel` preserves positive semidefiniteness. -/
theorem posSemidef_singleLossChannel (η : ℝ) (N : ℕ)
    {ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hρ : ρ.PosSemidef) :
    (singleLossChannel η N ρ).PosSemidef := by
  rw [singleLossChannel_def]
  exact Matrix.posSemidef_sum _ fun r _ ↦ hρ.mul_mul_conjTranspose_same _

/-- `singleLossChannel` preserves density matrices for `0 ≤ η ≤ 1`. -/
theorem isDensityMatrix_singleLossChannel (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ)
    {ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hρ : ρ.IsDensityMatrix) :
    (singleLossChannel η N ρ).IsDensityMatrix := by
  rw [singleLossChannel_eq_krausChannel]
  exact (Matrix.isQuantumChannel_krausChannel
    (sum_conjTranspose_mul_singleLossKraus η h0 h1 N)).isDensityMatrix hρ

/-- Trace-norm contractivity of `singleLossChannel` for `0 ≤ η ≤ 1`. -/
theorem traceNorm_singleLossChannel_le (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N : ℕ)
    (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (singleLossChannel η N X).traceNorm ≤ X.traceNorm :=
  traceNorm_krausChannel_le (singleLossKraus η N)
    (sum_conjTranspose_mul_singleLossKraus η h0 h1 N) X

/-- Born total-variation contraction under `singleLossChannel` for `0 ≤ η ≤ 1`. -/
theorem statisticalDistance_diagPMF_singleLossChannel_le (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (N : ℕ) (ρ σ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Computability.statisticalDistance
      (diagPMF (singleLossChannel η N ρ) (isDensityMatrix_singleLossChannel η h0 h1 N hρ))
      (diagPMF (singleLossChannel η N σ) (isDensityMatrix_singleLossChannel η h0 h1 N hσ)) ≤
      (1 / 2 : ℝ) * (ρ - σ).traceNorm :=
  statisticalDistance_diagPMF_krausChannel_le (singleLossKraus η N)
    (sum_conjTranspose_mul_singleLossKraus η h0 h1 N) ρ σ hρ hσ

/-- At unit transmissivity `η = 1`, `singleLossChannel 1 N` is the identity channel. -/
@[simp]
theorem singleLossChannel_one (N : ℕ) (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    singleLossChannel 1 N ρ = ρ := by
  rw [singleLossChannel_def]
  have h0 : singleLossKraus 1 N 0 = 1 := by
    ext k' k
    simp only [singleLossKraus_apply, Fin.val_zero, add_zero, sub_self, Real.sqrt_zero,
      Real.sqrt_one, one_pow, mul_one, Matrix.one_apply]
    by_cases h : k' = k
    · subst h; simp
    · simp [h, show (k' : ℕ) ≠ (k : ℕ) from fun heq ↦ h (Fin.ext heq)]
  rw [Finset.sum_eq_single 0]
  · simp [h0]
  · intro r _ hr
    have hr_pos : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
    have hKr : singleLossKraus 1 N r = 0 := by ext k' k; simp [singleLossKraus_apply, hr_pos]
    simp [hKr]
  · simp

private lemma sum_kraus_mul_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (i j : ι) :
    (∑ r : κ, M r * ρ * (M r)ᴴ) i j =
      ∑ a : ι, ∑ b : ι, ρ a b * (∑ r : κ, M r i a * star (M r j b)) := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma krausChannel_comp_apply {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (A₂ : κ₂ → Matrix ι ι ℂ) (A₁ : κ₁ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (i j : ι) :
    Matrix.krausChannel A₂ (Matrix.krausChannel A₁ ρ) i j =
      ∑ a : ι, ∑ b : ι, ρ a b *
        (∑ r₂ : κ₂, ∑ r₁ : κ₁, (A₂ r₂ * A₁ r₁) i a * star ((A₂ r₂ * A₁ r₁) j b)) := by
  have hexpand : Matrix.krausChannel A₂ (Matrix.krausChannel A₁ ρ) =
      ∑ r : κ₂ × κ₁, (A₂ r.1 * A₁ r.2) * ρ * (A₂ r.1 * A₁ r.2)ᴴ := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.krausChannel_apply]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hexpand, sum_kraus_mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type]

private lemma singleLossKraus_mul (η₂ η₁ : ℝ) (N : ℕ) (r₂ r₁ : Fin (N + 1)) :
    singleLossKraus η₂ N r₂ * singleLossKraus η₁ N r₁ =
      Matrix.of fun k'' k : Fin (N + 1) ↦ singleLossCompKernel η₂ η₁ r₂ r₁ k'' k := by
  ext k'' k
  simp only [Matrix.mul_apply, singleLossKraus_apply_eq_entry, Matrix.of_apply,
    singleLossCompKernel]
  by_cases h : (k'' : ℕ) + (r₂ : ℕ) + (r₁ : ℕ) = (k : ℕ)
  · rw [Finset.sum_eq_single ⟨(k'' : ℕ) + (r₂ : ℕ), by omega⟩]
    · simp [h]
    · intro k' _ hk'
      simp [singleLossEntry, show (k'' : ℕ) + (r₂ : ℕ) ≠ (k' : ℕ) from
        fun heq ↦ hk' (Fin.ext heq.symm)]
    · simp
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun k' _ ↦ ?_
    dsimp only [singleLossEntry]; split_ifs with h1 h2
    · exact absurd (by omega : (k'' : ℕ) + (r₂ : ℕ) + (r₁ : ℕ) = (k : ℕ)) h
    · simp
    · simp
    · simp

/-- **Exact semigroup composition law for single-mode pure-loss channels**:
`singleLossChannel η₂ N (singleLossChannel η₁ N ρ) = singleLossChannel (η₁ * η₂) N ρ`
for all `0 ≤ η₁, η₂ ≤ 1`. -/
theorem singleLossChannel_comp (η₁ η₂ : ℝ) (h10 : 0 ≤ η₁) (h11 : η₁ ≤ 1)
    (h20 : 0 ≤ η₂) (h21 : η₂ ≤ 1) (N : ℕ) (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    singleLossChannel η₂ N (singleLossChannel η₁ N ρ) = singleLossChannel (η₁ * η₂) N ρ := by
  ext k''₁ k''₂
  rw [singleLossChannel_eq_krausChannel, singleLossChannel_eq_krausChannel,
    krausChannel_comp_apply, singleLossChannel_def,
    sum_kraus_mul_apply (singleLossKraus (η₁ * η₂) N) ρ k''₁ k''₂]
  simp_rw [singleLossKraus_mul, Matrix.of_apply, singleLossKraus_apply_eq_entry]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sum_singleLossCompKernel_fin_eq h10 h11 h20 h21 N k''₁ k''₂ a b]

end SingleModeLoss

/-! ### 2. Multi-Mode Pure-Loss Kraus Operators, Composition, and Mode Factorization -/

section MultiModeLoss

private lemma sum_prod_fockConfigLe_eq {m N : ℕ} (f : Fin m → Fin (N + 1) → ℂ)
    (hf : ∀ g : Fin m → Fin (N + 1), ¬ (∑ i, (g i : ℕ) ≤ N) → (∏ i, f i (g i)) = 0) :
    (∑ r : FockConfigLe m N,
        ∏ i : Fin m, f i ⟨r i, Nat.lt_succ_of_le (r.apply_le i)⟩) =
      ∏ i : Fin m, ∑ b : Fin (N + 1), f i b := by
  let S : Finset (Fin m → Fin (N + 1)) := Finset.univ.filter fun g ↦ ∑ i, (g i : ℕ) ≤ N
  have heq : (∑ r : FockConfigLe m N,
      ∏ i : Fin m, f i ⟨r i, Nat.lt_succ_of_le (r.apply_le i)⟩) =
      ∑ g ∈ S, ∏ i : Fin m, f i (g i) := by
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv ((FockConfigLe.equivFinSubtype m N).trans
      (Equiv.subtypeEquivRight fun g ↦ by simp [S])) _ _ fun _ ↦ rfl
  rw [heq]
  have hsub : (∑ g ∈ S, ∏ i : Fin m, f i (g i)) =
      ∑ g : Fin m → Fin (N + 1), ∏ i : Fin m, f i (g i) :=
    Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg ↦
      hf g fun hle ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  rw [hsub, ← Fintype.prod_sum]

/-- Multi-mode pure-loss Kraus operator $K_r(\eta)$ on `FockConfigLe m N` indexed by loss vector
`r : FockConfigLe m N`, with entry `(s', s)` given by the product of single-mode Kraus entries
whenever `∀ i, s' i + r i = s i` and `0` otherwise. -/
noncomputable def nonuniformLossKraus (m N : ℕ) (η : Fin m → ℝ) (r : FockConfigLe m N) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  Matrix.of fun s' s : FockConfigLe m N ↦
    if ∀ i : Fin m, s' i + r i = s i then
      ((∏ i : Fin m,
        Real.sqrt (Nat.choose (s i) (r i) : ℝ) *
          (Real.sqrt (η i)) ^ (s' i) * (Real.sqrt (1 - η i)) ^ (r i) : ℝ) : ℂ)
    else 0

theorem nonuniformLossKraus_def (m N : ℕ) (η : Fin m → ℝ) (r : FockConfigLe m N) :
    nonuniformLossKraus m N η r = Matrix.of fun s' s : FockConfigLe m N ↦
      if ∀ i : Fin m, s' i + r i = s i then
        ((∏ i : Fin m,
          Real.sqrt (Nat.choose (s i) (r i) : ℝ) *
            (Real.sqrt (η i)) ^ (s' i) * (Real.sqrt (1 - η i)) ^ (r i) : ℝ) : ℂ)
      else 0 := by rfl

@[simp, grind =]
theorem nonuniformLossKraus_apply (m N : ℕ) (η : Fin m → ℝ) (r s' s : FockConfigLe m N) :
    nonuniformLossKraus m N η r s' s =
      if ∀ i : Fin m, s' i + r i = s i then
        ((∏ i : Fin m,
          Real.sqrt (Nat.choose (s i) (r i) : ℝ) *
            (Real.sqrt (η i)) ^ (s' i) * (Real.sqrt (1 - η i)) ^ (r i) : ℝ) : ℂ)
      else 0 := by rfl

private lemma nonuniformLossKraus_apply_eq_prod (m N : ℕ) (η : Fin m → ℝ)
    (r s' s : FockConfigLe m N) :
    nonuniformLossKraus m N η r s' s =
      ∏ i : Fin m, singleLossEntry (η i) (s' i) (r i) (s i) := by
  rw [nonuniformLossKraus_apply]; split_ifs with h
  · rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp [singleLossEntry, h i]
  · push Not at h; obtain ⟨i₀, hi₀⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [singleLossEntry, hi₀])).symm

/-- **Kraus completeness for multi-mode pure loss**:
`∑ r : FockConfigLe m N, (nonuniformLossKraus m N η r)ᴴ * nonuniformLossKraus m N η r = 1`
when `0 ≤ η i ≤ 1` for all `i`. -/
theorem sum_conjTranspose_mul_nonuniformLossKraus (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1) :
    ∑ r : FockConfigLe m N, (nonuniformLossKraus m N η r)ᴴ * nonuniformLossKraus m N η r = 1 := by
  ext s₁ s₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    nonuniformLossKraus_apply_eq_prod, Matrix.one_apply]
  by_cases hs : s₁ = s₂
  · subst hs; simp only [↓reduceIte]
    have hinner : ∀ r : FockConfigLe m N,
        (∑ s' : FockConfigLe m N,
          star (∏ i : Fin m, singleLossEntry (η i) (s' i) (r i) (s₁ i)) *
            ∏ i : Fin m, singleLossEntry (η i) (s' i) (r i) (s₁ i)) =
          ∏ i : Fin m, (((Nat.choose (s₁ i) (r i) : ℝ) * (η i) ^ (s₁ i - r i) *
            (1 - η i) ^ (r i) : ℝ) : ℂ) := by
      intro r
      by_cases hr : ∀ i : Fin m, r i ≤ s₁ i
      · let s'₀ : FockConfigLe m N := ⟨fun i ↦ s₁ i - r i,
          (Finset.sum_le_sum fun i _ ↦ Nat.sub_le (s₁ i) (r i)).trans s₁.sum_le⟩
        rw [Finset.sum_eq_single s'₀]
        · rw [star_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦
            singleLossEntry_mul_self (h0 i) (h1 i) (Nat.sub_add_cancel (hr i))
        · intro s' _ hs'
          have hex : ∃ i : Fin m, s' i + r i ≠ s₁ i := by
            by_contra hall; push Not at hall
            exact hs' (FockConfigLe.ext fun i ↦ Nat.eq_sub_of_add_eq (hall i))
          obtain ⟨i₀, hi₀⟩ := hex
          have hz : singleLossEntry (η i₀) (s' i₀) (r i₀) (s₁ i₀) = 0 := ite_eq_right hi₀
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz]; simp
        · simp
      · push Not at hr; obtain ⟨i₀, hi₀⟩ := hr
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])]
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        have hz : singleLossEntry (η i₀) (s' i₀) (r i₀) (s₁ i₀) = 0 :=
          ite_eq_right (by omega)
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz]; simp
    simp_rw [hinner]
    let f : Fin m → Fin (N + 1) → ℂ := fun i b ↦
      (((Nat.choose (s₁ i) (b : ℕ) : ℝ) * (η i) ^ (s₁ i - (b : ℕ)) *
        (1 - η i) ^ (b : ℕ) : ℝ) : ℂ)
    have hf : ∀ g : Fin m → Fin (N + 1), ¬ (∑ i, (g i : ℕ) ≤ N) → (∏ i, f i (g i)) = 0 := by
      intro g hg
      have hex : ∃ i : Fin m, s₁ i < (g i : ℕ) := by
        by_contra hall; push Not at hall
        exact hg ((Finset.sum_le_sum fun i _ ↦ hall i).trans s₁.sum_le)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [f, Nat.choose_eq_zero_of_lt hi₀])
    have hprod := sum_prod_fockConfigLe_eq f hf; dsimp only [f] at hprod; rw [hprod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hfin : (∑ b : Fin (N + 1),
        (((Nat.choose (s₁ i) (b : ℕ) : ℝ) * (η i) ^ (s₁ i - (b : ℕ)) *
          (1 - η i) ^ (b : ℕ) : ℝ) : ℂ)) =
        ∑ b ∈ Finset.range (N + 1),
          (((Nat.choose (s₁ i) b : ℝ) * (η i) ^ (s₁ i - b) * (1 - η i) ^ b : ℝ) : ℂ) :=
      Fin.sum_univ_eq_sum_range (fun b : ℕ ↦
        (((Nat.choose (s₁ i) b : ℝ) * (η i) ^ (s₁ i - b) * (1 - η i) ^ b : ℝ) : ℂ)) (N + 1)
    rw [hfin, ← Complex.ofReal_sum,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (s₁.apply_le i)))]
    · rw [sum_binomial_prob, Complex.ofReal_one]
    · intro b _ hb; simp [Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hb))]
  · simp only [hs, ↓reduceIte]
    have hex : ∃ i : Fin m, s₁ i ≠ s₂ i := by
      by_contra hall; push Not at hall; exact hs (FockConfigLe.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    by_cases h1 : s' i₀ + r i₀ = s₁ i₀
    · have h2 : s' i₀ + r i₀ ≠ s₂ i₀ := fun heq ↦ hi₀ (h1.symm.trans heq)
      have hz : singleLossEntry (η i₀) (s' i₀) (r i₀) (s₂ i₀) = 0 := ite_eq_right h2
      have hp : (∏ i : Fin m, singleLossEntry (η i) (s' i) (r i) (s₂ i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hz
      rw [hp]; simp
    · have hz : singleLossEntry (η i₀) (s' i₀) (r i₀) (s₁ i₀) = 0 := ite_eq_right h1
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz]; simp

/-- Multi-mode nonuniform pure-loss quantum channel on
`Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ`:
`ρ ↦ ∑ r, nonuniformLossKraus m N η r * ρ * (nonuniformLossKraus m N η r)ᴴ`. -/
noncomputable def nonuniformLossChannel (m N : ℕ) (η : Fin m → ℝ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  ∑ r : FockConfigLe m N,
    nonuniformLossKraus m N η r * ρ * (nonuniformLossKraus m N η r)ᴴ

theorem nonuniformLossChannel_def (m N : ℕ) (η : Fin m → ℝ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N η ρ =
      ∑ r : FockConfigLe m N,
        nonuniformLossKraus m N η r * ρ * (nonuniformLossKraus m N η r)ᴴ := by rfl

theorem nonuniformLossChannel_eq_krausChannel (m N : ℕ) (η : Fin m → ℝ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N η ρ = Matrix.krausChannel (nonuniformLossKraus m N η) ρ := by rfl

/-- Trace preservation of `nonuniformLossChannel` when `0 ≤ η i ≤ 1` for all `i`. -/
theorem trace_nonuniformLossChannel (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    (nonuniformLossChannel m N η ρ).trace = ρ.trace := by
  rw [nonuniformLossChannel_eq_krausChannel]
  exact (Matrix.isQuantumChannel_krausChannel
    (sum_conjTranspose_mul_nonuniformLossKraus m N η h0 h1)).isTracePreservingMap ρ

/-- `nonuniformLossChannel` preserves positive semidefiniteness. -/
theorem posSemidef_nonuniformLossChannel (m N : ℕ) (η : Fin m → ℝ)
    {ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ} (hρ : ρ.PosSemidef) :
    (nonuniformLossChannel m N η ρ).PosSemidef := by
  rw [nonuniformLossChannel_def]
  exact Matrix.posSemidef_sum _ fun r _ ↦ hρ.mul_mul_conjTranspose_same _

/-- `nonuniformLossChannel` preserves density matrices when `0 ≤ η i ≤ 1` for all `i`. -/
theorem isDensityMatrix_nonuniformLossChannel (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1)
    {ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ} (hρ : ρ.IsDensityMatrix) :
    (nonuniformLossChannel m N η ρ).IsDensityMatrix := by
  rw [nonuniformLossChannel_eq_krausChannel]
  exact (Matrix.isQuantumChannel_krausChannel
    (sum_conjTranspose_mul_nonuniformLossKraus m N η h0 h1)).isDensityMatrix hρ

/-- Trace-norm contractivity of `nonuniformLossChannel` when `0 ≤ η i ≤ 1` for all `i`. -/
theorem traceNorm_nonuniformLossChannel_le (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1)
    (X : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    (nonuniformLossChannel m N η X).traceNorm ≤ X.traceNorm :=
  traceNorm_krausChannel_le (nonuniformLossKraus m N η)
    (sum_conjTranspose_mul_nonuniformLossKraus m N η h0 h1) X

/-- Born total-variation contraction under `nonuniformLossChannel` when `0 ≤ η i ≤ 1` for all `i`.
-/
theorem statisticalDistance_diagPMF_nonuniformLossChannel_le (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1)
    (ρ σ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ)
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Computability.statisticalDistance
      (diagPMF (nonuniformLossChannel m N η ρ)
        (isDensityMatrix_nonuniformLossChannel m N η h0 h1 hρ))
      (diagPMF (nonuniformLossChannel m N η σ)
        (isDensityMatrix_nonuniformLossChannel m N η h0 h1 hσ)) ≤
      (1 / 2 : ℝ) * (ρ - σ).traceNorm :=
  statisticalDistance_diagPMF_krausChannel_le (nonuniformLossKraus m N η)
    (sum_conjTranspose_mul_nonuniformLossKraus m N η h0 h1) ρ σ hρ hσ

/-- At unit transmissivity `η = 1` (`fun _ ↦ 1`), `nonuniformLossChannel m N 1` is the identity
channel. -/
@[simp]
theorem nonuniformLossChannel_one (m N : ℕ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N 1 ρ = ρ := by
  rw [nonuniformLossChannel_def]
  have h0 : nonuniformLossKraus m N 1 (FockConfigLe.zero m N) = 1 := by
    ext s' s
    simp only [nonuniformLossKraus_apply, FockConfigLe.zero_apply, add_zero, Pi.one_apply,
      sub_self, Real.sqrt_zero, Real.sqrt_one, one_pow, mul_one, Nat.choose_zero_right,
      Nat.cast_one, Matrix.one_apply]
    by_cases h : s' = s
    · subst h; simp
    · simp [h, show ¬ ∀ i : Fin m, s' i = s i from fun hall ↦ h (FockConfigLe.ext hall)]
  rw [Finset.sum_eq_single (FockConfigLe.zero m N)]
  · simp [h0]
  · intro r _ hr
    have hex : ∃ i : Fin m, r i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hr (FockConfigLe.ext fun i ↦ by simpa using hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hKr : nonuniformLossKraus m N 1 r = 0 := by
      ext s' s; rw [nonuniformLossKraus_apply]; split_ifs with h
      · have hfac : Real.sqrt (Nat.choose (s i₀) (r i₀) : ℝ) *
            (Real.sqrt ((1 : Fin m → ℝ) i₀)) ^ (s' i₀) *
            (Real.sqrt (1 - (1 : Fin m → ℝ) i₀)) ^ (r i₀) = 0 := by simp [hi₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hfac, Complex.ofReal_zero]; rfl
      · rfl
    rw [hKr]; simp
  · simp

private lemma nonuniformLossKraus_mul (m N : ℕ) (η₂ η₁ : Fin m → ℝ)
    (r₂ r₁ : FockConfigLe m N) :
    nonuniformLossKraus m N η₂ r₂ * nonuniformLossKraus m N η₁ r₁ =
      Matrix.of fun s'' s : FockConfigLe m N ↦
        ∏ i : Fin m, singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (r₁ i) (s'' i) (s i) := by
  ext s'' s
  simp only [Matrix.mul_apply, nonuniformLossKraus_apply_eq_prod, Matrix.of_apply]
  by_cases h : ∀ i : Fin m, s'' i + r₂ i + r₁ i = s i
  · let s'₀ : FockConfigLe m N := ⟨fun i ↦ s'' i + r₂ i,
      (Finset.sum_le_sum fun i _ ↦ by have := h i; omega).trans s.sum_le⟩
    rw [Finset.sum_eq_single s'₀]
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [singleLossCompKernel, h i, s'₀]
    · intro s' _ hs'
      have hex : ∃ i : Fin m, s'' i + r₂ i ≠ s' i := by
        by_contra hall; push Not at hall; exact hs' (FockConfigLe.ext fun i ↦ (hall i).symm)
      obtain ⟨i₀, hi₀⟩ := hex
      have hz : singleLossEntry (η₂ i₀) (s'' i₀) (r₂ i₀) (s' i₀) = 0 := ite_eq_right hi₀
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz]; simp
    · simp
  · push Not at h; obtain ⟨i₀, hi₀⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [singleLossCompKernel, hi₀])]
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    by_cases h1 : s'' i₀ + r₂ i₀ = s' i₀
    · have h2 : s' i₀ + r₁ i₀ ≠ s i₀ := fun heq ↦ hi₀ (by omega)
      have hz : singleLossEntry (η₁ i₀) (s' i₀) (r₁ i₀) (s i₀) = 0 := ite_eq_right h2
      have hp : (∏ i : Fin m, singleLossEntry (η₁ i) (s' i) (r₁ i) (s i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hz
      rw [hp]; simp
    · have hz : singleLossEntry (η₂ i₀) (s'' i₀) (r₂ i₀) (s' i₀) = 0 := ite_eq_right h1
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz]; simp

/-- **Exact composition law for multi-mode pure-loss channels**:
`nonuniformLossChannel m N η₂ (nonuniformLossChannel m N η₁ ρ) =`
`nonuniformLossChannel m N (fun i ↦ η₁ i * η₂ i) ρ`
when `0 ≤ η₁ i, η₂ i ≤ 1` for all `i`. -/
theorem nonuniformLossChannel_comp (m N : ℕ) (η₁ η₂ : Fin m → ℝ)
    (h10 : ∀ i, 0 ≤ η₁ i) (h11 : ∀ i, η₁ i ≤ 1)
    (h20 : ∀ i, 0 ≤ η₂ i) (h21 : ∀ i, η₂ i ≤ 1)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N η₂ (nonuniformLossChannel m N η₁ ρ) =
      nonuniformLossChannel m N (fun i ↦ η₁ i * η₂ i) ρ := by
  ext s''₁ s''₂
  rw [nonuniformLossChannel_eq_krausChannel, nonuniformLossChannel_eq_krausChannel,
    krausChannel_comp_apply, nonuniformLossChannel_def,
    sum_kraus_mul_apply (nonuniformLossKraus m N (fun i ↦ η₁ i * η₂ i)) ρ s''₁ s''₂]
  simp_rw [nonuniformLossKraus_mul, Matrix.of_apply, nonuniformLossKraus_apply_eq_prod]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  congr 1
  have hL_inner : ∀ r₂ : FockConfigLe m N,
      (∑ r₁ : FockConfigLe m N,
        (∏ i : Fin m, singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (r₁ i) (s''₁ i) (s₁ i)) *
          star (∏ i : Fin m, singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (r₁ i) (s''₂ i) (s₂ i))) =
        ∏ i : Fin m, ∑ b₁ : Fin (N + 1),
          singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (b₁ : ℕ) (s''₁ i) (s₁ i) *
            star (singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (b₁ : ℕ) (s''₂ i) (s₂ i)) := by
    intro r₂; simp_rw [star_prod, ← Finset.prod_mul_distrib]
    refine sum_prod_fockConfigLe_eq (fun i b₁ ↦
      singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (b₁ : ℕ) (s''₁ i) (s₁ i) *
        star (singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (b₁ : ℕ) (s''₂ i) (s₂ i))) ?_
    intro g hg
    have hex : ∃ i : Fin m, s₁ i < (g i : ℕ) := by
      by_contra hall; push Not at hall
      exact hg ((Finset.sum_le_sum fun i _ ↦ hall i).trans s₁.sum_le)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by simp [singleLossCompKernel, show s''₁ i₀ + r₂ i₀ + (g i₀ : ℕ) ≠ s₁ i₀ by omega])
  simp_rw [hL_inner]
  have hL_outer : (∑ r₂ : FockConfigLe m N, ∏ i : Fin m, ∑ b₁ : Fin (N + 1),
      singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (b₁ : ℕ) (s''₁ i) (s₁ i) *
        star (singleLossCompKernel (η₂ i) (η₁ i) (r₂ i) (b₁ : ℕ) (s''₂ i) (s₂ i))) =
      ∏ i : Fin m, ∑ b₂ : Fin (N + 1), ∑ b₁ : Fin (N + 1),
        singleLossCompKernel (η₂ i) (η₁ i) (b₂ : ℕ) (b₁ : ℕ) (s''₁ i) (s₁ i) *
          star (singleLossCompKernel (η₂ i) (η₁ i) (b₂ : ℕ) (b₁ : ℕ) (s''₂ i) (s₂ i)) := by
    refine sum_prod_fockConfigLe_eq (fun i b₂ ↦ ∑ b₁ : Fin (N + 1),
      singleLossCompKernel (η₂ i) (η₁ i) (b₂ : ℕ) (b₁ : ℕ) (s''₁ i) (s₁ i) *
        star (singleLossCompKernel (η₂ i) (η₁ i) (b₂ : ℕ) (b₁ : ℕ) (s''₂ i) (s₂ i))) ?_
    intro g hg
    have hex : ∃ i : Fin m, s₁ i < (g i : ℕ) := by
      by_contra hall; push Not at hall
      exact hg ((Finset.sum_le_sum fun i _ ↦ hall i).trans s₁.sum_le)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) (Finset.sum_eq_zero fun b₁ _ ↦ ?_)
    simp [singleLossCompKernel, show s''₁ i₀ + (g i₀ : ℕ) + (b₁ : ℕ) ≠ s₁ i₀ by omega]
  have hR_prod : (∑ r : FockConfigLe m N,
      (∏ i : Fin m, singleLossEntry (η₁ i * η₂ i) (s''₁ i) (r i) (s₁ i)) *
        star (∏ i : Fin m, singleLossEntry (η₁ i * η₂ i) (s''₂ i) (r i) (s₂ i))) =
      ∏ i : Fin m, ∑ b : Fin (N + 1),
        singleLossEntry (η₁ i * η₂ i) (s''₁ i) (b : ℕ) (s₁ i) *
          star (singleLossEntry (η₁ i * η₂ i) (s''₂ i) (b : ℕ) (s₂ i)) := by
    simp_rw [star_prod, ← Finset.prod_mul_distrib]
    refine sum_prod_fockConfigLe_eq (fun i b ↦
      singleLossEntry (η₁ i * η₂ i) (s''₁ i) (b : ℕ) (s₁ i) *
        star (singleLossEntry (η₁ i * η₂ i) (s''₂ i) (b : ℕ) (s₂ i))) ?_
    intro g hg
    have hex : ∃ i : Fin m, s₁ i < (g i : ℕ) := by
      by_contra hall; push Not at hall
      exact hg ((Finset.sum_le_sum fun i _ ↦ hall i).trans s₁.sum_le)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by simp [singleLossEntry, show s''₁ i₀ + (g i₀ : ℕ) ≠ s₁ i₀ by omega])
  rw [hL_outer, hR_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact sum_singleLossCompKernel_fin_eq (h10 i) (h11 i) (h20 i) (h21 i) N
    ⟨s''₁ i, Nat.lt_succ_of_le (s''₁.apply_le i)⟩ ⟨s''₂ i, Nat.lt_succ_of_le (s''₂.apply_le i)⟩
    ⟨s₁ i, Nat.lt_succ_of_le (s₁.apply_le i)⟩ ⟨s₂ i, Nat.lt_succ_of_le (s₂.apply_le i)⟩

/-- Single-mode pure-loss Kraus operator acting on mode `i : Fin m` of `FockConfigLe m N` with
transmissivity `t : ℝ` and photon-loss count `r : Fin (N + 1)`. -/
noncomputable def singleModeLossKraus (m N : ℕ) (i : Fin m) (t : ℝ) (r : Fin (N + 1)) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  Matrix.of fun s' s : FockConfigLe m N ↦
    if (∀ j, j ≠ i → s' j = s j) ∧ s' i + (r : ℕ) = s i then
      ((Real.sqrt (Nat.choose (s i) r : ℝ) * (Real.sqrt t) ^ (s' i) *
        (Real.sqrt (1 - t)) ^ (r : ℕ) : ℝ) : ℂ)
    else 0

theorem singleModeLossKraus_def (m N : ℕ) (i : Fin m) (t : ℝ) (r : Fin (N + 1)) :
    singleModeLossKraus m N i t r = Matrix.of fun s' s : FockConfigLe m N ↦
      if (∀ j, j ≠ i → s' j = s j) ∧ s' i + (r : ℕ) = s i then
        ((Real.sqrt (Nat.choose (s i) r : ℝ) * (Real.sqrt t) ^ (s' i) *
          (Real.sqrt (1 - t)) ^ (r : ℕ) : ℝ) : ℂ)
      else 0 := by rfl

@[simp, grind =]
theorem singleModeLossKraus_apply (m N : ℕ) (i : Fin m) (t : ℝ) (r : Fin (N + 1))
    (s' s : FockConfigLe m N) :
    singleModeLossKraus m N i t r s' s =
      if (∀ j, j ≠ i → s' j = s j) ∧ s' i + (r : ℕ) = s i then
        ((Real.sqrt (Nat.choose (s i) r : ℝ) * (Real.sqrt t) ^ (s' i) *
          (Real.sqrt (1 - t)) ^ (r : ℕ) : ℝ) : ℂ)
      else 0 := by rfl

/-- Single-mode pure-loss quantum channel acting on mode `i : Fin m` of `FockConfigLe m N` with
transmissivity `t : ℝ`. -/
noncomputable def singleModeLossChannel (m N : ℕ) (i : Fin m) (t : ℝ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  ∑ r : Fin (N + 1), singleModeLossKraus m N i t r * ρ * (singleModeLossKraus m N i t r)ᴴ

theorem singleModeLossChannel_def (m N : ℕ) (i : Fin m) (t : ℝ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    singleModeLossChannel m N i t ρ =
      ∑ r : Fin (N + 1), singleModeLossKraus m N i t r * ρ * (singleModeLossKraus m N i t r)ᴴ := by
  rfl

theorem singleModeLossChannel_eq_krausChannel (m N : ℕ) (i : Fin m) (t : ℝ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    singleModeLossChannel m N i t ρ = Matrix.krausChannel (singleModeLossKraus m N i t) ρ := by rfl

private lemma singleModeLossKraus_eq_nonuniformLossKraus_single (m N : ℕ) (i : Fin m) (t : ℝ)
    (r : Fin (N + 1)) :
    singleModeLossKraus m N i t r =
      nonuniformLossKraus m N (Function.update 1 i t)
        (FockConfigLe.single m N i (r : ℕ) (Nat.le_of_lt_succ r.2)) := by
  ext s' s
  rw [singleModeLossKraus_apply, nonuniformLossKraus_apply]
  have hiff : ((∀ j, j ≠ i → s' j = s j) ∧ s' i + (r : ℕ) = s i) ↔
      ∀ j, s' j + FockConfigLe.single m N i (r : ℕ) (Nat.le_of_lt_succ r.2) j = s j := by
    constructor
    · rintro ⟨hne, heq⟩ j
      by_cases hj : j = i
      · subst hj; simp [heq]
      · simp [hj, hne j hj]
    · intro hall
      refine ⟨fun j hj ↦ ?_, by simpa using hall i⟩
      have hj' := hall j
      rw [FockConfigLe.single_apply, Pi.single_eq_of_ne hj, add_zero] at hj'
      exact hj'
  by_cases h : (∀ j, j ≠ i → s' j = s j) ∧ s' i + (r : ℕ) = s i
  · have h' := hiff.mp h
    rw [ite_eq_left h, ite_eq_left h']; congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj, h.1 j hj]
    · simp
  · have h' := mt hiff.mpr h
    rw [ite_eq_right h, ite_eq_right h']

/-- `singleModeLossChannel m N i t` coincides with
`nonuniformLossChannel m N (Function.update 1 i t)`. -/
theorem singleModeLossChannel_eq_nonuniformLossChannel (m N : ℕ) (i : Fin m) (t : ℝ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    singleModeLossChannel m N i t ρ =
      nonuniformLossChannel m N (Function.update 1 i t) ρ := by
  rw [singleModeLossChannel_def, nonuniformLossChannel_def]
  simp_rw [singleModeLossKraus_eq_nonuniformLossKraus_single]
  let f : Fin (N + 1) → FockConfigLe m N :=
    fun r ↦ FockConfigLe.single m N i (r : ℕ) (Nat.le_of_lt_succ r.2)
  have hf_inj : Function.Injective f := fun r₁ r₂ hr ↦
    Fin.ext (FockConfigLe.single_injective m N i _ _ hr)
  refine Fintype.sum_of_injective f hf_inj _ _ ?_ fun _ ↦ rfl
  intro r hr
  have hex : ∃ j : Fin m, j ≠ i ∧ r j ≠ 0 := by
    by_contra hall; push Not at hall; apply hr
    refine ⟨⟨r i, Nat.lt_succ_of_le (r.apply_le i)⟩, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp [f]
    · simp [f, hj, hall j hj]
  obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := hex
  have hKr : nonuniformLossKraus m N (Function.update 1 i t) r = 0 := by
    ext s' s; rw [nonuniformLossKraus_apply]; split_ifs with h
    · have hfac : Real.sqrt (Nat.choose (s j₀) (r j₀) : ℝ) *
          (Real.sqrt (Function.update (1 : Fin m → ℝ) i t j₀)) ^ (s' j₀) *
          (Real.sqrt (1 - Function.update (1 : Fin m → ℝ) i t j₀)) ^ (r j₀) = 0 := by
        simp [hj₀_ne, hj₀_pos]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hfac, Complex.ofReal_zero]; rfl
    · rfl
  simp [hKr]

private lemma update_one_nonneg {m : ℕ} (k : Fin m) {t : ℝ} (ht : 0 ≤ t) (x : Fin m) :
    0 ≤ Function.update (1 : Fin m → ℝ) k t x := by by_cases hx : x = k <;> simp [hx, ht]

private lemma update_one_le_one {m : ℕ} (k : Fin m) {t : ℝ} (ht : t ≤ 1) (x : Fin m) :
    Function.update (1 : Fin m → ℝ) k t x ≤ 1 := by by_cases hx : x = k <;> simp [hx, ht]

/-- Single-mode pure-loss channels on `FockConfigLe m N` commute pairwise. -/
theorem commute_singleModeLossChannel (m N : ℕ) (i j : Fin m) (t₁ t₂ : ℝ)
    (ht10 : 0 ≤ t₁) (ht11 : t₁ ≤ 1) (ht20 : 0 ≤ t₂) (ht21 : t₂ ≤ 1)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    singleModeLossChannel m N i t₁ (singleModeLossChannel m N j t₂ ρ) =
      singleModeLossChannel m N j t₂ (singleModeLossChannel m N i t₁ ρ) := by
  rw [singleModeLossChannel_eq_nonuniformLossChannel,
    singleModeLossChannel_eq_nonuniformLossChannel,
    singleModeLossChannel_eq_nonuniformLossChannel, singleModeLossChannel_eq_nonuniformLossChannel,
    nonuniformLossChannel_comp m N _ _ (update_one_nonneg j ht20) (update_one_le_one j ht21)
      (update_one_nonneg i ht10) (update_one_le_one i ht11),
    nonuniformLossChannel_comp m N _ _ (update_one_nonneg i ht10) (update_one_le_one i ht11)
      (update_one_nonneg j ht20) (update_one_le_one j ht21)]
  congr 1; ext x; ring

private lemma singleModeLossChannel_cons_list (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1) (i : Fin m) (L : List (Fin m)) (hiL : i ∉ L)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    singleModeLossChannel m N i (η i)
        (nonuniformLossChannel m N (fun j ↦ if j ∈ L then η j else 1) ρ) =
      nonuniformLossChannel m N (fun j ↦ if j ∈ i :: L then η j else 1) ρ := by
  rw [singleModeLossChannel_eq_nonuniformLossChannel,
    nonuniformLossChannel_comp m N _ _
      (fun j ↦ by split_ifs; exacts [h0 j, zero_le_one])
      (fun j ↦ by split_ifs; exacts [h1 j, le_rfl])
      (update_one_nonneg i (h0 i)) (update_one_le_one i (h1 i))]
  congr 1; ext j
  by_cases hj : j = i
  · subst hj; simp [hiL]
  · simp [hj]

private lemma foldr_singleModeLossChannel_eq (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1) :
    ∀ (L : List (Fin m)), L.Nodup →
      ∀ ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ,
        L.foldr (fun i acc ↦ singleModeLossChannel m N i (η i) acc) ρ =
          nonuniformLossChannel m N (fun j ↦ if j ∈ L then η j else 1) ρ
  | [], _, ρ => by exact (nonuniformLossChannel_one m N ρ).symm
  | i :: L, hnodup, ρ => by
    obtain ⟨hiL, hL⟩ := List.nodup_cons.mp hnodup
    rw [List.foldr_cons, foldr_singleModeLossChannel_eq m N η h0 h1 L hL ρ]
    exact singleModeLossChannel_cons_list m N η h0 h1 i L hiL ρ

/-- **Factorization of the multi-mode nonuniform pure-loss channel into single-mode channels
(`foldr`)**: `nonuniformLossChannel m N η` factors as the ordered composition of single-mode loss
channels across `List.finRange m`. -/
theorem nonuniformLossChannel_eq_foldr_singleModeLossChannel (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N η ρ =
      (List.finRange m).foldr (fun i acc ↦ singleModeLossChannel m N i (η i) acc) ρ := by
  rw [foldr_singleModeLossChannel_eq m N η h0 h1 (List.finRange m) (List.nodup_finRange m) ρ]
  simp

private lemma foldl_singleModeLossChannel_eq (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1) :
    ∀ (L : List (Fin m)), L.Nodup →
      ∀ ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ,
        L.foldl (fun acc i ↦ singleModeLossChannel m N i (η i) acc) ρ =
          nonuniformLossChannel m N (fun j ↦ if j ∈ L then η j else 1) ρ
  | [], _, ρ => by exact (nonuniformLossChannel_one m N ρ).symm
  | i :: L, hnodup, ρ => by
    obtain ⟨hiL, hL⟩ := List.nodup_cons.mp hnodup
    simp only [List.foldl_cons]
    have hrec : ∀ (M : List (Fin m)), M.Nodup → (∀ x ∈ M, x ≠ i) →
        ∀ σ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ,
          M.foldl (fun acc k ↦ singleModeLossChannel m N k (η k) acc)
            (singleModeLossChannel m N i (η i) σ) =
            singleModeLossChannel m N i (η i)
              (M.foldl (fun acc k ↦ singleModeLossChannel m N k (η k) acc) σ) := by
      intro M hM hne σ
      induction M generalizing σ with
      | nil => rfl
      | cons k M' ih =>
        obtain ⟨_, hM'⟩ := List.nodup_cons.mp hM
        simp only [List.foldl_cons]
        rw [commute_singleModeLossChannel m N k i (η k) (η i) (h0 k) (h1 k) (h0 i) (h1 i) σ]
        exact ih hM' (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) _
    rw [hrec L hL (fun x hx hxi ↦ hiL (hxi ▸ hx)) ρ,
      foldl_singleModeLossChannel_eq m N η h0 h1 L hL ρ]
    exact singleModeLossChannel_cons_list m N η h0 h1 i L hiL ρ

/-- **Factorization of the multi-mode nonuniform pure-loss channel into single-mode channels
(`foldl`)**: `nonuniformLossChannel m N η` factors as the left-folded composition of single-mode
loss channels across `List.finRange m`. -/
theorem nonuniformLossChannel_eq_foldl_singleModeLossChannel (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ η i) (h1 : ∀ i, η i ≤ 1)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N η ρ =
      (List.finRange m).foldl (fun acc i ↦ singleModeLossChannel m N i (η i) acc) ρ := by
  rw [foldl_singleModeLossChannel_eq m N η h0 h1 (List.finRange m) (List.nodup_finRange m) ρ]
  simp


/-- At unit transmissivity `t = 1`, `singleModeLossChannel m N i 1` is the identity channel. -/
@[simp]
theorem singleModeLossChannel_one (m N : ℕ) (i : Fin m)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    singleModeLossChannel m N i 1 ρ = ρ := by
  rw [singleModeLossChannel_eq_nonuniformLossChannel]
  have h1 : Function.update (1 : Fin m → ℝ) i 1 = 1 := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [h1, nonuniformLossChannel_one]

/-- Consecutive single-mode pure-loss channels on the same mode `i` multiply transmissivities. -/
theorem singleModeLossChannel_comp_self (m N : ℕ) (i : Fin m) (t₁ t₂ : ℝ)
    (ht10 : 0 ≤ t₁) (ht11 : t₁ ≤ 1) (ht20 : 0 ≤ t₂) (ht21 : t₂ ≤ 1)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    singleModeLossChannel m N i t₂ (singleModeLossChannel m N i t₁ ρ) =
      singleModeLossChannel m N i (t₁ * t₂) ρ := by
  rw [singleModeLossChannel_eq_nonuniformLossChannel,
    singleModeLossChannel_eq_nonuniformLossChannel,
    singleModeLossChannel_eq_nonuniformLossChannel,
    nonuniformLossChannel_comp m N _ _ (update_one_nonneg i ht10) (update_one_le_one i ht11)
      (update_one_nonneg i ht20) (update_one_le_one i ht21)]
  congr 1; ext j; by_cases hj : j = i <;> simp [hj]

/-- Absorbing a preceding single-mode pure-loss channel on mode `i` into a multi-mode
nonuniform pure-loss channel multiplies the `i`-th transmissivity. -/
theorem nonuniformLossChannel_comp_singleModeLossChannel (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ j, 0 ≤ η j) (h1 : ∀ j, η j ≤ 1) (i : Fin m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N η (singleModeLossChannel m N i t ρ) =
      nonuniformLossChannel m N (Function.update η i (t * η i)) ρ := by
  rw [singleModeLossChannel_eq_nonuniformLossChannel,
    nonuniformLossChannel_comp m N _ _ (update_one_nonneg i ht0) (update_one_le_one i ht1) h0 h1]
  congr 1; ext j; by_cases hj : j = i <;> simp [hj]

/-- Absorbing a trailing single-mode pure-loss channel on mode `i` into a multi-mode
nonuniform pure-loss channel multiplies the `i`-th transmissivity. -/
theorem singleModeLossChannel_comp_nonuniformLossChannel (m N : ℕ) (η : Fin m → ℝ)
    (h0 : ∀ j, 0 ≤ η j) (h1 : ∀ j, η j ≤ 1) (i : Fin m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    singleModeLossChannel m N i t (nonuniformLossChannel m N η ρ) =
      nonuniformLossChannel m N (Function.update η i (η i * t)) ρ := by
  rw [singleModeLossChannel_eq_nonuniformLossChannel,
    nonuniformLossChannel_comp m N _ _ h0 h1 (update_one_nonneg i ht0) (update_one_le_one i ht1)]
  congr 1; ext j; by_cases hj : j = i <;> simp [hj]

end MultiModeLoss

end PaperLib.LinearOptics
