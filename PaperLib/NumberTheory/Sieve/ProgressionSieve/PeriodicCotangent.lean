/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs
public import PaperLib.NumberTheory.Sieve.ProgressionSieve.PreissmannMaximal

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Periodic Cotangent Kernels, Preissmann's Identity, and Weighted Cotangent Hilbert Bounds

This module defines the `1`-periodic cotangent Hilbert kernel `periodicCotKernel`, proves
Preissmann's three-term periodic cotangent identity, establishes both uniform and per-index
weighted row-square sum bounds (cancelling `π²` via `∑_{k ≥ 1} k⁻² = π² / 6`), and combines
Preissmann's weighted $L^2$ expansion with the lifted maximal estimate from `PreissmannMaximal`
to prove the per-index weighted periodic cotangent Hilbert inequality with constant `3 / 2`
(Montgomery–Vaughan 1973, *Mathematika* 20, 119–134; Preissmann 1984, *Enseign. Math.* 30,
95–113).

## Main declarations

* `ProgressionSieve.periodicCotKernel`, `ProgressionSieve.periodicCotKernel_self`,
  `ProgressionSieve.periodicCotKernel_of_ne`, `ProgressionSieve.periodicCotKernel_swap`,
  `ProgressionSieve.periodicCotKernel_neg`.
* `ProgressionSieve.periodicCotKernel_three_term`,
  `ProgressionSieve.periodicCotKernel_sq_sum_erase_le`,
  `ProgressionSieve.weighted_periodicCotKernel_sq_sum_erase_le`.
* `ProgressionSieve.weighted_periodic_cotangent_hilbert_le`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### 1. Periodic Cotangent Kernel, Preissmann's Identity, and Row-Square Sum Bounds -/

private lemma wc_pc_distNearestInt_eq (β : ℝ) : distNearestInt β = |β - round β| := rfl

private lemma wc_pc_distNearestInt_le_abs_sub_int (β : ℝ) (k : ℤ) :
    distNearestInt β ≤ |β - (k : ℝ)| := by
  rw [wc_pc_distNearestInt_eq]
  exact round_le β k

/-- The `1`-periodic cotangent Hilbert kernel `cot(π(θ_m - θ_n))` for `m ≠ n`, guarded to `0` on
the diagonal `m = n`. -/
@[expose]
def periodicCotKernel {ι : Type*} (θ : ι → ℝ) (m n : ι) : ℝ := by
  classical
  exact if m = n then 0 else
    Real.cos (Real.pi * (θ m - θ n)) / Real.sin (Real.pi * (θ m - θ n))

/-- On the diagonal `m = n`, `periodicCotKernel θ m m = 0`. -/
@[scoped simp]
theorem periodicCotKernel_self {ι : Type*} (θ : ι → ℝ) (m : ι) :
    periodicCotKernel θ m m = 0 := by
  classical
  simp [periodicCotKernel]

/-- Off the diagonal `m ≠ n`, `periodicCotKernel θ m n = cos(π(θ_m - θ_n)) / sin(π(θ_m - θ_n))`. -/
theorem periodicCotKernel_of_ne {ι : Type*} (θ : ι → ℝ) {m n : ι} (h : m ≠ n) :
    periodicCotKernel θ m n =
      Real.cos (Real.pi * (θ m - θ n)) / Real.sin (Real.pi * (θ m - θ n)) := by
  classical
  simp [periodicCotKernel, h]

/-- Skew-symmetry `periodicCotKernel θ n m = -periodicCotKernel θ m n`. -/
theorem periodicCotKernel_swap {ι : Type*} (θ : ι → ℝ) (m n : ι) :
    periodicCotKernel θ n m = -periodicCotKernel θ m n := by
  by_cases h : m = n
  · subst h
    simp
  · rw [periodicCotKernel_of_ne θ (Ne.symm h), periodicCotKernel_of_ne θ h,
      show Real.pi * (θ n - θ m) = -(Real.pi * (θ m - θ n)) by ring,
      Real.cos_neg, Real.sin_neg, div_neg]

/-- Negating the frequency family negates `periodicCotKernel`. -/
theorem periodicCotKernel_neg {ι : Type*} (θ : ι → ℝ) (m n : ι) :
    periodicCotKernel (-θ) m n = -periodicCotKernel θ m n := by
  by_cases h : m = n
  · subst h
    simp
  · rw [periodicCotKernel_of_ne (-θ) h, periodicCotKernel_of_ne θ h, Pi.neg_apply, Pi.neg_apply,
      show Real.pi * (-θ m - -θ n) = -(Real.pi * (θ m - θ n)) by ring,
      Real.cos_neg, Real.sin_neg, div_neg]

/-- **Preissmann's three-term periodic cotangent identity**: for pairwise distinct indices
`k, m, n` with nonvanishing sines, `periodicCotKernel θ k m * periodicCotKernel θ k n` equals
`periodicCotKernel θ m n * (periodicCotKernel θ k m - periodicCotKernel θ k n) - 1`. -/
theorem periodicCotKernel_three_term {ι : Type*} (θ : ι → ℝ) {m n k : ι}
    (hkm : k ≠ m) (hkn : k ≠ n) (hmn : m ≠ n)
    (hsin_km : Real.sin (Real.pi * (θ k - θ m)) ≠ 0)
    (hsin_kn : Real.sin (Real.pi * (θ k - θ n)) ≠ 0)
    (hsin_mn : Real.sin (Real.pi * (θ m - θ n)) ≠ 0) :
    periodicCotKernel θ k m * periodicCotKernel θ k n =
      periodicCotKernel θ m n * (periodicCotKernel θ k m - periodicCotKernel θ k n) - 1 := by
  rw [periodicCotKernel_of_ne θ hkm, periodicCotKernel_of_ne θ hkn, periodicCotKernel_of_ne θ hmn]
  set a : ℝ := Real.pi * (θ k - θ m)
  set b : ℝ := Real.pi * (θ k - θ n)
  have hba : Real.pi * (θ m - θ n) = b - a := by
    dsimp [a, b]
    ring
  have hsin_ba : Real.sin (b - a) ≠ 0 := hba ▸ hsin_mn
  rw [hba]
  field_simp [hsin_km, hsin_kn, hsin_ba]
  rw [Real.cos_sub, Real.sin_sub]
  ring

private lemma wc_pc_periodicCotKernel_mul_full {ι : Type*} [DecidableEq ι] {θ : ι → ℝ}
    (hsin : ∀ ⦃a b : ι⦄, a ≠ b → Real.sin (Real.pi * (θ a - θ b)) ≠ 0) (k m n : ι) :
    periodicCotKernel θ k m * periodicCotKernel θ k n =
      (if m = n then periodicCotKernel θ k m ^ 2 else 0) +
        periodicCotKernel θ m n * (periodicCotKernel θ k m - periodicCotKernel θ k n) +
        (if k = m then periodicCotKernel θ m n ^ 2 else 0) +
        (if k = n then periodicCotKernel θ m n ^ 2 else 0) -
        (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) := by
  by_cases hmn : m = n
  · subst hmn
    simp [sq]
  · simp only [hmn, ↓reduceIte, zero_add]
    by_cases hkm : k = m
    · subst hkm
      simp [hmn, sq]
    · by_cases hkn : k = n
      · subst hkn
        simp only [hkm, ↓reduceIte, periodicCotKernel_self, mul_zero, sub_zero, ne_eq,
          not_true_eq_false, and_false, false_and, periodicCotKernel_swap θ k m]
        ring
      · simp only [hkm, ↓reduceIte, hkn, ne_eq, not_false_eq_true, hmn, and_self, add_zero]
        exact periodicCotKernel_three_term θ hkm hkn hmn (hsin hkm) (hsin hkn) (hsin hmn)

private def wc_pc_centeredLift {ι : Type*} (θ : ι → ℝ) (n m : ι) : ℝ :=
  Int.fract (θ m - θ n + 1 / 2) - 1 / 2

private lemma wc_pc_centeredLift_self {ι : Type*} (θ : ι → ℝ) (n : ι) :
    wc_pc_centeredLift θ n n = 0 := by
  dsimp [wc_pc_centeredLift]
  rw [sub_self, zero_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, sub_self]

private lemma wc_pc_distNearestInt_le_centeredLift_sub {ι : Type*} (θ : ι → ℝ) (n m₁ m₂ : ι) :
    distNearestInt (θ m₁ - θ m₂) ≤ |wc_pc_centeredLift θ n m₁ - wc_pc_centeredLift θ n m₂| := by
  set k : ℤ := ⌊θ m₁ - θ n + 1 / 2⌋ - ⌊θ m₂ - θ n + 1 / 2⌋
  have hdiff : wc_pc_centeredLift θ n m₁ - wc_pc_centeredLift θ n m₂ =
      θ m₁ - θ m₂ - (k : ℝ) := by
    dsimp [wc_pc_centeredLift, k]
    rw [← Int.self_sub_floor (θ m₁ - θ n + 1 / 2), ← Int.self_sub_floor (θ m₂ - θ n + 1 / 2)]
    push_cast
    ring
  rw [hdiff]
  exact wc_pc_distNearestInt_le_abs_sub_int (θ m₁ - θ m₂) k

private lemma wc_pc_three_mul_cot_sq_le_centeredLift {ι : Type*} (θ : ι → ℝ) {n m : ι}
    (hmn : m ≠ n) (hpos : 0 < |wc_pc_centeredLift θ n m|) :
    3 * (periodicCotKernel θ m n) ^ 2 + 1 ≤
      (3 / Real.pi ^ 2) * (wc_pc_centeredLift θ n m)⁻¹ ^ 2 := by
  set d : ℝ := wc_pc_centeredLift θ n m
  have hd_half : |d| ≤ 1 / 2 := by
    have h0 := Int.fract_nonneg (θ m - θ n + 1 / 2)
    have h1 := Int.fract_lt_one (θ m - θ n + 1 / 2)
    dsimp [d, wc_pc_centeredLift]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hcot_sq : (periodicCotKernel θ m n) ^ 2 =
      (Real.cos (Real.pi * |d|) / Real.sin (Real.pi * |d|)) ^ 2 := by
    set k : ℤ := ⌊θ m - θ n + 1 / 2⌋
    have hpi : Real.pi * (θ m - θ n) = Real.pi * d + (k : ℤ) * Real.pi := by
      dsimp [d, wc_pc_centeredLift, k]
      rw [← Int.self_sub_floor (θ m - θ n + 1 / 2)]
      ring
    rw [periodicCotKernel_of_ne θ hmn, hpi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
      mul_div_mul_left _ _ (zpow_ne_zero k (by norm_num))]
    rcases le_or_gt 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0]
    · rw [abs_of_neg hd0, mul_neg, Real.cos_neg, Real.sin_neg, div_neg, neg_sq]
  rw [hcot_sq]
  refine (three_mul_cot_sq_add_one_le_inv_sq
    (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])).trans_eq ?_
  rw [inv_pow, ← sq_abs d]
  field_simp [Real.pi_ne_zero, hpos.ne']

private lemma wc_pc_split_erase_pos_neg {ι : Type*} [DecidableEq ι] (S : Finset ι) (d w : ι → ℝ)
    {n : ι} (hn : n ∈ S) (hdn : d n = 0) (hne0 : ∀ m ∈ S.erase n, d m ≠ 0) :
    ∑ m ∈ S.erase n, w m * (d m)⁻¹ ^ 2 =
      ∑ m ∈ S.filter (fun m ↦ 0 < d m), w m * (d m)⁻¹ ^ 2 +
        ∑ m ∈ S.filter (fun m ↦ 0 < (-d) m), w m * ((-d) m)⁻¹ ^ 2 := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase S (fun m ↦ (if 0 < d m then w m * (d m)⁻¹ ^ 2 else 0) +
      (if 0 < (-d) m then w m * ((-d) m)⁻¹ ^ 2 else 0)) hn]
  rw [show (if 0 < d n then w n * (d n)⁻¹ ^ 2 else 0) +
      (if 0 < (-d) n then w n * ((-d) n)⁻¹ ^ 2 else 0) = 0 by simp [hdn], zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Pi.neg_apply, inv_neg, neg_sq]
  rcases lt_trichotomy 0 (d m) with hlt | heq | hgt
  · simp [hlt, show ¬ (0 < -d m) by linarith]
  · exact absurd heq.symm (hne0 m hm)
  · simp [show 0 < -d m by linarith, show ¬ (0 < d m) by linarith]

private lemma wc_pc_sum_inv_sq_pos_side {ι : Type*} (S : Finset ι) (d : ι → ℝ) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → η ≤ |d m₁ - d m₂|)
    (n : ι) (hn : n ∈ S) (hdn : d n = 0) :
    ∑ m ∈ S.filter (fun m ↦ 0 < d m), (d m)⁻¹ ^ 2 ≤ Real.pi ^ 2 / (6 * η ^ 2) := by
  classical
  set Sp : Finset ι := S.filter (fun m ↦ 0 < d m)
  set T : Finset ℝ := Sp.image d
  set g : Fin T.card ↪o ℝ := T.orderEmbOfFin rfl
  have hinj : Set.InjOn d Sp := fun m₁ hm₁ m₂ hm₂ h_eq ↦ by
    by_contra hne
    have hle := hsep m₁ (Finset.mem_filter.mp hm₁).1 m₂ (Finset.mem_filter.mp hm₂).1 hne
    rw [h_eq, sub_self, abs_zero] at hle
    linarith
  have hS_eq : ∑ m ∈ Sp, (d m)⁻¹ ^ 2 = ∑ i : Fin T.card, (g i)⁻¹ ^ 2 := by
    calc ∑ m ∈ Sp, (d m)⁻¹ ^ 2
        = ∑ x ∈ T, x⁻¹ ^ 2 := (Finset.sum_image (f := fun x : ℝ ↦ x⁻¹ ^ 2) hinj).symm
      _ = ∑ x ∈ Finset.univ.image g, x⁻¹ ^ 2 := by
            rw [Finset.image_orderEmbOfFin_univ T rfl]
      _ = ∑ i : Fin T.card, (g i)⁻¹ ^ 2 :=
            Finset.sum_image fun _ _ _ _ h ↦ g.injective h
  have hgap : ∀ (j : ℕ) (hj : j < T.card), ((j + 1 : ℕ) : ℝ) * η ≤ g ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨m, hmSp, hdm⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl ⟨0, hj⟩)
      have hm_pos : 0 < d m := (Finset.mem_filter.mp hmSp).2
      have hmn : m ≠ n := fun heq ↦ lt_irrefl 0 (hdn ▸ heq ▸ hm_pos)
      have hle := hsep m (Finset.mem_filter.mp hmSp).1 n hn hmn
      rw [hdn, sub_zero, abs_of_pos hm_pos, hdm] at hle
      simpa using hle
    | succ j ih =>
      intro hj
      have hj0 : j < T.card := Nat.lt_of_succ_lt hj
      obtain ⟨m₁, hm₁Sp, hm₁⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl ⟨j, hj0⟩)
      obtain ⟨m₂, hm₂Sp, hm₂⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl ⟨j + 1, hj⟩)
      have hlt : g ⟨j, hj0⟩ < g ⟨j + 1, hj⟩ := g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hne : m₂ ≠ m₁ := fun heq ↦ by
        rw [← hm₁, ← hm₂, heq] at hlt
        exact lt_irrefl _ hlt
      have hle := hsep m₂ (Finset.mem_filter.mp hm₂Sp).1 m₁ (Finset.mem_filter.mp hm₁Sp).1 hne
      rw [hm₁, hm₂, abs_of_pos (sub_pos.mpr hlt)] at hle
      have hstep := ih hj0
      push_cast at hstep ⊢
      linarith
  have hsum_le : ∑ i : Fin T.card, (g i)⁻¹ ^ 2 ≤
      (∑ i : Fin T.card, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) ^ 2) / η ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) * η :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hη
    rw [inv_pow]
    exact (inv_anti₀ (pow_pos hi 2) (pow_le_pow_left₀ hi.le (hgap i.val i.isLt) 2)).trans_eq
      (by ring)
  have hzeta : ∑ i : Fin T.card, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2),
      ← Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    exact sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_zeta_two
  rw [hS_eq]
  exact hsum_le.trans ((div_le_div_of_nonneg_right hzeta (sq_nonneg η)).trans_eq (by ring))

/-- **Periodic cotangent row-square sum bound** (Preissmann 1984): for any finite index set `S`,
`n ∈ S`, and `η > 0` separating all distinct points of `S` modulo `1`
(`η ≤ distNearestInt (θ m₁ - θ m₂)`),
`∑_{m ∈ S \ {n}} cot²(π(θ_m - θ_n)) ≤ 1 / (3 η²) - (|S| - 1) / 3`. -/
theorem periodicCotKernel_sq_sum_erase_le {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {θ : ι → ℝ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → η ≤ distNearestInt (θ m₁ - θ m₂))
    {n : ι} (hn : n ∈ S) :
    ∑ m ∈ S.erase n, (periodicCotKernel θ m n) ^ 2 ≤
      1 / (3 * η ^ 2) - ((S.card : ℝ) - 1) / 3 := by
  let d : ι → ℝ := wc_pc_centeredLift θ n
  have hdn : d n = 0 := wc_pc_centeredLift_self θ n
  have hd_sep : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → η ≤ |d m₁ - d m₂| := fun m₁ hm₁ m₂ hm₂ hne ↦
    (hsep m₁ hm₁ m₂ hm₂ hne).trans (wc_pc_distNearestInt_le_centeredLift_sub θ n m₁ m₂)
  have hne0 : ∀ m ∈ S.erase n, d m ≠ 0 := fun m hm h0 ↦ by
    have hge := hd_sep m (Finset.mem_of_mem_erase hm) n hn (Finset.ne_of_mem_erase hm)
    rw [h0, hdn, sub_self, abs_zero] at hge
    linarith
  have hpos_s := wc_pc_sum_inv_sq_pos_side S d hη hd_sep n hn hdn
  have hneg_s := wc_pc_sum_inv_sq_pos_side S (-d) hη
    (fun m₁ hm₁ m₂ hm₂ hne ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hd_sep m₁ hm₁ m₂ hm₂ hne)
    n hn (by simp [hdn])
  have hsplit := wc_pc_split_erase_pos_neg S d (fun _ ↦ 1) hn hdn hne0
  simp only [one_mul] at hsplit
  have hd_sum : ∑ m ∈ S.erase n, (d m)⁻¹ ^ 2 ≤ Real.pi ^ 2 / (3 * η ^ 2) := by
    rw [hsplit, show Real.pi ^ 2 / (3 * η ^ 2) =
      Real.pi ^ 2 / (6 * η ^ 2) + Real.pi ^ 2 / (6 * η ^ 2) by ring]
    exact add_le_add hpos_s hneg_s
  have h3_sum : ∑ m ∈ S.erase n, (3 * (periodicCotKernel θ m n) ^ 2 + 1) ≤ 1 / η ^ 2 := by
    calc ∑ m ∈ S.erase n, (3 * (periodicCotKernel θ m n) ^ 2 + 1)
        ≤ ∑ m ∈ S.erase n, (3 / Real.pi ^ 2) * (d m)⁻¹ ^ 2 :=
          Finset.sum_le_sum fun m hm ↦ wc_pc_three_mul_cot_sq_le_centeredLift θ
            (Finset.ne_of_mem_erase hm) (abs_pos.mpr (hne0 m hm))
      _ = (3 / Real.pi ^ 2) * ∑ m ∈ S.erase n, (d m)⁻¹ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * η ^ 2)) :=
          mul_le_mul_of_nonneg_left hd_sum (by positivity)
      _ = 1 / η ^ 2 := by field_simp [Real.pi_ne_zero, hη.ne']
  have hexp : ∑ m ∈ S.erase n, (3 * (periodicCotKernel θ m n) ^ 2 + 1) =
      3 * ∑ m ∈ S.erase n, (periodicCotKernel θ m n) ^ 2 + ((S.card : ℝ) - 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_one,
      Finset.card_erase_of_mem hn, Nat.cast_sub (Finset.card_pos.mpr ⟨n, hn⟩), Nat.cast_one]
  rw [show 1 / (3 * η ^ 2) = (1 / η ^ 2) / 3 by ring]
  linarith

private lemma wc_pc_sum_weighted_inv_sq_pos_side {ι : Type*} (S : Finset ι) (d η : ι → ℝ)
    (hη_pos : ∀ m ∈ S, 0 < η m)
    (hsep : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → max (η m₁) (η m₂) ≤ |d m₁ - d m₂|)
    (n : ι) (hn : n ∈ S) (hdn : d n = 0) :
    η n * ∑ m ∈ S.filter (fun m ↦ 0 < d m), η m * (d m)⁻¹ ^ 2 ≤ 2 := by
  classical
  set Sp : Finset ι := S.filter (fun m ↦ 0 < d m)
  by_cases hSp : Sp.Nonempty
  · set T : Finset ℝ := Sp.image d
    let K : ℕ := T.card
    set e : Fin K ↪o ℝ := T.orderEmbOfFin rfl
    have hK_pos : 0 < K := Finset.card_pos.mpr (hSp.image d)
    have hinj : Set.InjOn d Sp := fun m₁ hm₁ m₂ hm₂ h_eq ↦ by
      by_contra hne
      have hle := hsep m₁ (Finset.mem_filter.mp hm₁).1 m₂ (Finset.mem_filter.mp hm₂).1 hne
      rw [h_eq, sub_self, abs_zero] at hle
      linarith [(le_max_left _ _).trans hle, hη_pos m₁ (Finset.mem_filter.mp hm₁).1]
    have hmem_Sp : ∀ i : Fin K, ∃ m ∈ Sp, d m = e i := fun i ↦
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl i)
    let idx : Fin K → ι := fun i ↦ Classical.choose (hmem_Sp i)
    have hidx_Sp : ∀ i : Fin K, idx i ∈ Sp := fun i ↦ (Classical.choose_spec (hmem_Sp i)).1
    have hidx_S : ∀ i : Fin K, idx i ∈ S := fun i ↦ (Finset.mem_filter.mp (hidx_Sp i)).1
    have hidx_eq : ∀ i : Fin K, d (idx i) = e i := fun i ↦ (Classical.choose_spec (hmem_Sp i)).2
    have hidx_inj : Function.Injective idx := fun i j hij ↦
      e.injective (by rw [← hidx_eq i, ← hidx_eq j, hij])
    have hbij : ∑ m ∈ Sp, η m * (d m)⁻¹ ^ 2 = ∑ i : Fin K, η (idx i) / (e i) ^ 2 := by
      have himg : (Finset.univ : Finset (Fin K)).image idx = Sp := by
        ext m
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hm⟩ ↦ hm ▸ hidx_Sp i, fun hm ↦ ?_⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (by
          rw [Finset.image_orderEmbOfFin_univ T rfl]
          exact Finset.mem_image_of_mem d hm)
        exact ⟨i, hinj (hidx_Sp i) hm (by rw [hidx_eq i, hi])⟩
      conv_lhs => rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hidx_eq i, inv_pow, div_eq_mul_inv]
    let a : ℕ → ℝ := fun j ↦ if hj : j < K then e ⟨j, hj⟩ - η (idx ⟨j, hj⟩) / 2 else 1
    let b : ℕ → ℝ := fun j ↦ if hj : j < K then e ⟨j, hj⟩ + η (idx ⟨j, hj⟩) / 2 else 2
    have hηn_pos : 0 < η n := hη_pos n hn
    have ha_ge : ∀ j (hj : j < K), η n / 2 ≤ a j := fun j hj ↦ by
      simp only [a, hj, ↓reduceDIte]
      have hd_pos : 0 < d (idx ⟨j, hj⟩) := (Finset.mem_filter.mp (hidx_Sp ⟨j, hj⟩)).2
      have hne : idx ⟨j, hj⟩ ≠ n := fun heq ↦ lt_irrefl 0 (hdn ▸ heq ▸ hd_pos)
      have hs := hsep (idx ⟨j, hj⟩) (hidx_S ⟨j, hj⟩) n hn hne
      rw [hdn, sub_zero, abs_of_pos hd_pos, hidx_eq] at hs
      linarith [(le_max_left _ _).trans hs, (le_max_right _ _).trans hs]
    have hab_lt : ∀ j (hj : j < K), a j < b j := fun j hj ↦ by
      simp only [a, b, hj, ↓reduceDIte]
      linarith [hη_pos (idx ⟨j, hj⟩) (hidx_S ⟨j, hj⟩)]
    have hb_le_a : ∀ j (hj : j + 1 < K), b j ≤ a (j + 1) := fun j hj ↦ by
      have hj0 : j < K := by omega
      simp only [a, b, hj0, hj, ↓reduceDIte]
      have hlt : e ⟨j, hj0⟩ < e ⟨j + 1, hj⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hne : idx ⟨j + 1, hj⟩ ≠ idx ⟨j, hj0⟩ := fun heq ↦
        (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))) (hidx_inj heq).symm
      have hs := hsep (idx ⟨j + 1, hj⟩) (hidx_S ⟨j + 1, hj⟩) (idx ⟨j, hj0⟩) (hidx_S ⟨j, hj0⟩) hne
      rw [hidx_eq, hidx_eq, abs_of_pos (sub_pos.mpr hlt)] at hs
      linarith [(le_max_left _ _).trans hs, (le_max_right _ _).trans hs]
    have hterm_le : ∀ i : Fin K, η (idx i) / (e i) ^ 2 ≤ (a i.1)⁻¹ - (b i.1)⁻¹ := fun i ↦ by
      have hai : 0 < a i.1 := lt_of_lt_of_le (half_pos hηn_pos) (ha_ge i.1 i.2)
      have hbi : 0 < b i.1 := hai.trans (hab_lt i.1 i.2)
      have hab_mul : a i.1 * b i.1 ≤ (e i) ^ 2 := by
        simp only [a, b, i.2, ↓reduceDIte]
        nlinarith [sq_nonneg (η (idx i))]
      calc η (idx i) / (e i) ^ 2
          ≤ η (idx i) / (a i.1 * b i.1) :=
            div_le_div_of_nonneg_left (hη_pos (idx i) (hidx_S i)).le (mul_pos hai hbi) hab_mul
        _ = (b i.1 - a i.1) / (a i.1 * b i.1) := by
            simp only [a, b, i.2, ↓reduceDIte]
            ring
        _ = (a i.1)⁻¹ - (b i.1)⁻¹ := by field_simp [hai.ne', hbi.ne']
    have htel : ∀ m (hm : m < K),
        ∑ j ∈ Finset.range (m + 1), ((a j)⁻¹ - (b j)⁻¹) ≤ (a 0)⁻¹ - (b m)⁻¹ := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ihm =>
        intro hm
        rw [Finset.sum_range_succ]
        have hbm_pos : 0 < b m :=
          (lt_of_lt_of_le (half_pos hηn_pos) (ha_ge m (by omega))).trans (hab_lt m (by omega))
        linarith [ihm (Nat.lt_of_succ_lt hm), inv_anti₀ hbm_pos (hb_le_a m hm)]
    have hsum_le : ∑ i : Fin K, η (idx i) / (e i) ^ 2 ≤ (η n / 2)⁻¹ := by
      have htelK := htel (K - 1) (Nat.sub_lt hK_pos one_pos)
      rw [show K - 1 + 1 = K by omega] at htelK
      have hb_pos : 0 < b (K - 1) :=
        (lt_of_lt_of_le (half_pos hηn_pos)
          (ha_ge _ (Nat.sub_lt hK_pos one_pos))).trans (hab_lt _ (Nat.sub_lt hK_pos one_pos))
      calc ∑ i : Fin K, η (idx i) / (e i) ^ 2
          ≤ ∑ i : Fin K, ((a i.1)⁻¹ - (b i.1)⁻¹) := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ∑ j ∈ Finset.range K, ((a j)⁻¹ - (b j)⁻¹) :=
            Fin.sum_univ_eq_sum_range (fun j ↦ (a j)⁻¹ - (b j)⁻¹) K
        _ ≤ (a 0)⁻¹ := by linarith [inv_pos.mpr hb_pos]
        _ ≤ (η n / 2)⁻¹ := inv_anti₀ (half_pos hηn_pos) (ha_ge 0 hK_pos)
    rw [hbij]
    refine (mul_le_mul_of_nonneg_left hsum_le hηn_pos.le).trans_eq ?_
    field_simp [hηn_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSp]
    simp

/-- **Per-index weighted periodic cotangent row-square sum bound**: if `θ` is per-index modulo-`1`
spaced with radii `η`, then for any `S : Finset ι` and `n ∈ S`,
`∑_{m ∈ S \ {n}} η_m cot²(π(θ_m - θ_n)) ≤ 4 / (π² η_n) - (∑_{m ∈ S \ {n}} η_m) / 3`. -/
theorem weighted_periodicCotKernel_sq_sum_erase_le {ι : Type*} [DecidableEq ι]
    {η θ : ι → ℝ} (hθ : IsPerIndexSpacedModOne η θ) (S : Finset ι) {n : ι} (hn : n ∈ S) :
    ∑ m ∈ S.erase n, η m * (periodicCotKernel θ m n) ^ 2 ≤
      4 / (Real.pi ^ 2 * η n) - (∑ m ∈ S.erase n, η m) / 3 := by
  let d : ι → ℝ := wc_pc_centeredLift θ n
  have hdn : d n = 0 := wc_pc_centeredLift_self θ n
  have hd_sep : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → max (η m₁) (η m₂) ≤ |d m₁ - d m₂| :=
    fun m₁ _ m₂ _ hne ↦ (hθ.2 hne).trans (wc_pc_distNearestInt_le_centeredLift_sub θ n m₁ m₂)
  have hη_pos : ∀ m ∈ S, 0 < η m := fun m _ ↦ (hθ.1 m).1
  have hηn_pos : 0 < η n := (hθ.1 n).1
  have hne0 : ∀ m ∈ S.erase n, d m ≠ 0 := fun m hm h0 ↦ by
    have hge := hd_sep m (Finset.mem_of_mem_erase hm) n hn (Finset.ne_of_mem_erase hm)
    rw [h0, hdn, sub_self, abs_zero] at hge
    linarith [(le_max_right _ _).trans hge]
  have hpos_s := wc_pc_sum_weighted_inv_sq_pos_side S d η hη_pos hd_sep n hn hdn
  have hneg_s := wc_pc_sum_weighted_inv_sq_pos_side S (-d) η hη_pos
    (fun m₁ hm₁ m₂ hm₂ hne ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hd_sep m₁ hm₁ m₂ hm₂ hne)
    n hn (by simp [hdn])
  have hsplit := wc_pc_split_erase_pos_neg S d η hn hdn hne0
  have hd_wsum : η n * ∑ m ∈ S.erase n, η m * (d m)⁻¹ ^ 2 ≤ 4 := by
    rw [hsplit, mul_add]
    linarith [hpos_s, hneg_s]
  have hterm : ∀ m ∈ S.erase n,
      η m * ((periodicCotKernel θ m n) ^ 2 + 1 / 3) ≤
        (1 / Real.pi ^ 2) * (η m * (d m)⁻¹ ^ 2) := fun m hm ↦ by
    have hc := wc_pc_three_mul_cot_sq_le_centeredLift θ
      (Finset.ne_of_mem_erase hm) (abs_pos.mpr (hne0 m hm))
    change 3 * (periodicCotKernel θ m n) ^ 2 + 1 ≤ (3 / Real.pi ^ 2) * (d m)⁻¹ ^ 2 at hc
    have hc3 : (periodicCotKernel θ m n) ^ 2 + 1 / 3 ≤ (1 / Real.pi ^ 2) * (d m)⁻¹ ^ 2 := by
      have h3_eq : (3 / Real.pi ^ 2) * (d m)⁻¹ ^ 2 = 3 * ((1 / Real.pi ^ 2) * (d m)⁻¹ ^ 2) :=
        by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hc3 (hθ.1 m).1.le).trans_eq (by ring)
  have hcomb : η n * ∑ m ∈ S.erase n, η m * ((periodicCotKernel θ m n) ^ 2 + 1 / 3) ≤
      4 / Real.pi ^ 2 := by
    calc η n * ∑ m ∈ S.erase n, η m * ((periodicCotKernel θ m n) ^ 2 + 1 / 3)
        ≤ η n * ∑ m ∈ S.erase n, (1 / Real.pi ^ 2) * (η m * (d m)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hηn_pos.le
      _ = (1 / Real.pi ^ 2) * (η n * ∑ m ∈ S.erase n, η m * (d m)⁻¹ ^ 2) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ 4 / Real.pi ^ 2 :=
          (mul_le_mul_of_nonneg_left hd_wsum (by positivity : 0 ≤ (1 : ℝ) / Real.pi ^ 2)).trans_eq
            (by ring)
  have hdiv : ∑ m ∈ S.erase n, η m * ((periodicCotKernel θ m n) ^ 2 + 1 / 3) ≤
      4 / (Real.pi ^ 2 * η n) := by
    rw [show 4 / (Real.pi ^ 2 * η n) = (4 / Real.pi ^ 2) / η n by ring, le_div_iff₀ hηn_pos]
    linarith
  have hexp : ∑ m ∈ S.erase n, η m * ((periodicCotKernel θ m n) ^ 2 + 1 / 3) =
      ∑ m ∈ S.erase n, η m * (periodicCotKernel θ m n) ^ 2 + (∑ m ∈ S.erase n, η m) / 3 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  linarith

/-! ### 2. Periodic Lifting, Preissmann's $L^2$ Expansion, and Weighted Cotangent Bound -/

private lemma wc_pc_periodic_offDiag_pos_fract_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {η θ u : κ → ℝ} (hθ : IsPerIndexSpacedModOne η θ) (hu : ∀ p, 0 ≤ u p) :
    ∑ pq ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun pq : κ × κ ↦ pq.1 ≠ pq.2 ∧ 0 < Int.fract (θ pq.2 - θ pq.1) ∧
          Int.fract (θ pq.2 - θ pq.1) < 1 / 2),
        η pq.1 * Real.sqrt (η pq.1 * η pq.2) * (periodicCotKernel θ pq.1 pq.2) ^ 2 *
          (u pq.1 * u pq.2) ≤
      (200 / (49 * Real.pi ^ 2)) * ∑ p : κ, u p ^ 2 := by
  classical
  let F : κ × Fin 50 → ℝ := fun pj ↦ Int.fract (θ pj.1) + (pj.2.val : ℝ)
  let D : κ × Fin 50 → ℝ := fun pj ↦ η pj.1
  let U : κ × Fin 50 → ℝ := fun pj ↦ u pj.1
  have hD_pos : ∀ a, 0 < D a := fun a ↦ (hθ.1 a.1).1
  have hU_nn : ∀ a, 0 ≤ U a := fun a ↦ hu a.1
  have hF_sep : Pairwise (fun a b ↦ max (D a) (D b) ≤ |F a - F b|) := fun a b hab ↦ by
    dsimp only
    by_cases hp : a.1 = b.1
    · have hj : a.2 ≠ b.2 := fun hj_eq ↦ hab (Prod.ext hp hj_eq)
      have hj_val : (a.2.val : ℤ) ≠ (b.2.val : ℤ) := fun hv ↦ hj (Fin.ext (Int.ofNat.inj hv))
      have h1 : (1 : ℝ) ≤ |((a.2.val : ℤ) - (b.2.val : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj_val)
      have hdiff : F a - F b = ((a.2.val : ℤ) - (b.2.val : ℤ) : ℝ) := by
        dsimp [F]
        rw [hp]
        push_cast
        ring
      have hmax_le : max (D a) (D b) ≤ 1 / 2 := by
        dsimp [D]
        rw [hp, max_self]
        exact (hθ.1 b.1).2
      rw [hdiff]
      linarith
    · set k_ab : ℤ := ⌊θ a.1⌋ - ⌊θ b.1⌋ - (a.2.val : ℤ) + (b.2.val : ℤ)
      have hdiff : F a - F b = θ a.1 - θ b.1 - (k_ab : ℝ) := by
        dsimp [F, k_ab]
        rw [← Int.self_sub_floor (θ a.1), ← Int.self_sub_floor (θ b.1)]
        push_cast
        ring
      rw [hdiff]
      exact (hθ.2 hp).trans (wc_pc_distNearestInt_le_abs_sub_int (θ a.1 - θ b.1) k_ab)
  have hupper := sum_upper_weighted_offDiag_le hD_pos hU_nn hF_sep
  have hU_sum : ∑ a : κ × Fin 50, U a ^ 2 = 50 * ∑ p : κ, u p ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [U, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hU_sum] at hupper
  set P_fwd : Finset (κ × κ) := (Finset.univ ×ˢ Finset.univ).filter
    (fun pq : κ × κ ↦ pq.1 ≠ pq.2 ∧ 0 < Int.fract (θ pq.2 - θ pq.1) ∧
      Int.fract (θ pq.2 - θ pq.1) < 1 / 2)
  set U_prod : Finset ((κ × Fin 50) × (κ × Fin 50)) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun AB ↦ F AB.1 < F AB.2)
  set g_term : κ × κ → ℝ := fun pq ↦
    η pq.1 * Real.sqrt (η pq.1 * η pq.2) * (periodicCotKernel θ pq.1 pq.2) ^ 2 * (u pq.1 * u pq.2)
  set G_term : (κ × Fin 50) × (κ × Fin 50) → ℝ := fun AB ↦
    D AB.1 * Real.sqrt (D AB.1 * D AB.2) * ((F AB.2 - F AB.1)⁻¹) ^ 2 * (U AB.1 * U AB.2)
  have hupper_prod : ∑ AB ∈ U_prod, G_term AB ≤ 200 * ∑ p : κ, u p ^ 2 := by
    have hprod_eq : ∑ AB ∈ U_prod, G_term AB =
        ∑ a : κ × Fin 50, ∑ b ∈ Finset.univ.filter (fun b ↦ F a < F b), G_term (a, b) := by
      simp only [U_prod, Finset.sum_filter, ← Finset.sum_product']
    linarith
  let emb : (κ × κ) × Fin 49 → (κ × Fin 50) × (κ × Fin 50) := fun pqj ↦
    ((pqj.1.1, ⟨pqj.2.val, by omega⟩),
      if Int.fract (θ pqj.1.1) ≤ Int.fract (θ pqj.1.2) then
        (pqj.1.2, ⟨pqj.2.val, by omega⟩)
      else (pqj.1.2, ⟨pqj.2.val + 1, by omega⟩))
  have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
    have hp : x.1.1 = y.1.1 := congrArg (fun z ↦ z.1.1) hxy
    have hj : x.2.val = y.2.val := congrArg (fun z ↦ z.1.2.val) hxy
    have hq : x.1.2 = y.1.2 := by
      have h2 := congrArg (fun z ↦ z.2.1) hxy
      dsimp [emb] at h2
      split_ifs at h2
      · exact h2
      · exact h2
      · exact h2
      · exact h2
    exact Prod.ext (Prod.ext hp hq) (Fin.ext hj)
  have hemb_gap : ∀ pq ∈ P_fwd, ∀ j : Fin 49,
      F (emb (pq, j)).2 - F (emb (pq, j)).1 = Int.fract (θ pq.2 - θ pq.1) := fun pq hpq j ↦ by
    have hfr := (Int.fract_fract_sub_fract (θ pq.2) (θ pq.1)).symm
    dsimp [emb, F]
    split_ifs with hle
    · have h0 : 0 ≤ Int.fract (θ pq.2) - Int.fract (θ pq.1) := sub_nonneg.mpr hle
      have h1 : Int.fract (θ pq.2) - Int.fract (θ pq.1) < 1 := by
        linarith [Int.fract_lt_one (θ pq.2), Int.fract_nonneg (θ pq.1)]
      rw [hfr, Int.fract_eq_self.mpr ⟨h0, h1⟩]
      ring
    · push Not at hle
      have h0 : 0 ≤ Int.fract (θ pq.2) - Int.fract (θ pq.1) + 1 := by
        linarith [Int.fract_nonneg (θ pq.2), Int.fract_lt_one (θ pq.1)]
      have h1 : Int.fract (θ pq.2) - Int.fract (θ pq.1) + 1 < 1 := by linarith
      rw [hfr, ← Int.fract_add_one (Int.fract (θ pq.2) - Int.fract (θ pq.1)),
        Int.fract_eq_self.mpr ⟨h0, h1⟩]
      push_cast
      ring
  have hemb_mem : ∀ pqj ∈ P_fwd ×ˢ (Finset.univ : Finset (Fin 49)), emb pqj ∈ U_prod := by
    intro pqj hpqj
    have hpq : pqj.1 ∈ P_fwd := (Finset.mem_product.mp hpqj).1
    have hpos : 0 < Int.fract (θ pqj.1.2 - θ pqj.1.1) := (Finset.mem_filter.mp hpq).2.2.1
    rw [← hemb_gap pqj.1 hpq pqj.2] at hpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      sub_pos.mp hpos⟩
  have hcot_le_inv : ∀ pq ∈ P_fwd,
      (periodicCotKernel θ pq.1 pq.2) ^ 2 ≤
        (1 / Real.pi ^ 2) * ((Int.fract (θ pq.2 - θ pq.1))⁻¹) ^ 2 := fun pq hpq ↦ by
    obtain ⟨hne, hpos, hhalf⟩ := (Finset.mem_filter.mp hpq).2
    set Δ : ℝ := Int.fract (θ pq.2 - θ pq.1)
    set k : ℤ := -⌊θ pq.2 - θ pq.1⌋
    have hpi : Real.pi * (θ pq.1 - θ pq.2) = -(Real.pi * Δ) + (k : ℤ) * Real.pi := by
      dsimp [Δ, k]
      rw [← Int.self_sub_floor (θ pq.2 - θ pq.1)]
      push_cast
      ring
    have hcot_eq : (periodicCotKernel θ pq.1 pq.2) ^ 2 =
        (Real.cos (Real.pi * Δ) / Real.sin (Real.pi * Δ)) ^ 2 := by
      rw [periodicCotKernel_of_ne θ hne, hpi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
        mul_div_mul_left _ _ (zpow_ne_zero k (by norm_num)),
        Real.cos_neg, Real.sin_neg, div_neg, neg_sq]
    have htrig := three_mul_cot_sq_add_one_le_inv_sq
      (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
    rw [hcot_eq]
    have h3_eq : 3 / (Real.pi * Δ) ^ 2 = 3 * ((1 / Real.pi ^ 2) * (Δ⁻¹) ^ 2) := by
      rw [inv_pow]
      field_simp [Real.pi_ne_zero, hpos.ne']
    linarith
  have h49 : 49 * ∑ pq ∈ P_fwd, g_term pq ≤ (1 / Real.pi ^ 2) * ∑ AB ∈ U_prod, G_term AB := by
    have hlhs49 : 49 * ∑ pq ∈ P_fwd, g_term pq =
        ∑ pqj ∈ P_fwd ×ˢ (Finset.univ : Finset (Fin 49)), g_term pqj.1 := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
      norm_num
    rw [hlhs49]
    calc ∑ pqj ∈ P_fwd ×ˢ (Finset.univ : Finset (Fin 49)), g_term pqj.1
        ≤ ∑ pqj ∈ P_fwd ×ˢ (Finset.univ : Finset (Fin 49)),
            (1 / Real.pi ^ 2) * G_term (emb pqj) := by
          refine Finset.sum_le_sum fun pqj hpqj ↦ ?_
          have hpq : pqj.1 ∈ P_fwd := (Finset.mem_product.mp hpqj).1
          have hDq : D (emb pqj).2 = η pqj.1.2 := by
            dsimp [emb, D]
            split_ifs
            · rfl
            · rfl
          have hUq : U (emb pqj).2 = u pqj.1.2 := by
            dsimp [emb, U]
            split_ifs
            · rfl
            · rfl
          dsimp only [g_term, G_term]
          rw [show D (emb pqj).1 = η pqj.1.1 from rfl, hDq,
            show U (emb pqj).1 = u pqj.1.1 from rfl, hUq, hemb_gap pqj.1 hpq pqj.2]
          have hw_nn :
              0 ≤ η pqj.1.1 * Real.sqrt (η pqj.1.1 * η pqj.1.2) * (u pqj.1.1 * u pqj.1.2) :=
            mul_nonneg (mul_nonneg (hθ.1 pqj.1.1).1.le (Real.sqrt_nonneg _))
              (mul_nonneg (hu pqj.1.1) (hu pqj.1.2))
          have hm := mul_le_mul_of_nonneg_left (hcot_le_inv pqj.1 hpq) hw_nn
          linarith
      _ = (1 / Real.pi ^ 2) * ∑ AB ∈ (P_fwd ×ˢ (Finset.univ : Finset (Fin 49))).image emb,
            G_term AB := by
          rw [← Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
      _ ≤ (1 / Real.pi ^ 2) * ∑ AB ∈ U_prod, G_term AB := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
            (by positivity)
          · intro AB hAB
            obtain ⟨pqj, hpqj, rfl⟩ := Finset.mem_image.mp hAB
            exact hemb_mem pqj hpqj
          · intro AB _ _
            exact mul_nonneg (mul_nonneg (mul_nonneg (hD_pos AB.1).le (Real.sqrt_nonneg _))
              (sq_nonneg _)) (mul_nonneg (hU_nn AB.1) (hU_nn AB.2))
  have hcomb : 49 * ∑ pq ∈ P_fwd, g_term pq ≤ (200 / Real.pi ^ 2) * ∑ p : κ, u p ^ 2 := by
    calc 49 * ∑ pq ∈ P_fwd, g_term pq
        ≤ (1 / Real.pi ^ 2) * (200 * ∑ p : κ, u p ^ 2) :=
          h49.trans (mul_le_mul_of_nonneg_left hupper_prod (by positivity))
      _ = (200 / Real.pi ^ 2) * ∑ p : κ, u p ^ 2 := by ring
  change ∑ pq ∈ P_fwd, g_term pq ≤ (200 / (49 * Real.pi ^ 2)) * ∑ p : κ, u p ^ 2
  rw [show (200 : ℝ) / (49 * Real.pi ^ 2) = (200 / Real.pi ^ 2) / 49 by ring]
  linarith

private def wc_pc_weightedCotOp {κ : Type*} [Fintype κ] (η θ u : κ → ℝ) (k : κ) : ℝ :=
  Real.sqrt (η k) * ∑ m : κ, periodicCotKernel θ k m * (Real.sqrt (η m) * u m)

private lemma wc_pc_weightedCotOp_add {κ : Type*} [Fintype κ] (η θ u v : κ → ℝ) (k : κ) :
    wc_pc_weightedCotOp η θ (u + v) k = wc_pc_weightedCotOp η θ u k + wc_pc_weightedCotOp η θ v k :=
  by
  dsimp [wc_pc_weightedCotOp]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma wc_pc_weightedCotOp_smul {κ : Type*} [Fintype κ] (η θ : κ → ℝ) (c : ℝ) (u : κ → ℝ)
    (k : κ) : wc_pc_weightedCotOp η θ (c • u) k = c * wc_pc_weightedCotOp η θ u k := by
  dsimp [wc_pc_weightedCotOp]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma wc_pc_weighted_cot_preissmann {κ : Type*} [Fintype κ] [DecidableEq κ] {η θ : κ → ℝ}
    (hθ : IsPerIndexSpacedModOne η θ) (u : κ → ℝ) :
    ∑ k : κ, wc_pc_weightedCotOp η θ u k ^ 2 =
      2 * ∑ m : κ, (∑ k : κ, η k * periodicCotKernel θ k m) * u m * wc_pc_weightedCotOp η θ u m +
        ∑ m : κ, η m * (∑ k ∈ Finset.univ.erase m, η k * (periodicCotKernel θ k m) ^ 2) * u m ^ 2 +
        ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
          (periodicCotKernel θ m n) ^ 2 * (u m * u n) -
        ∑ k : κ, ∑ m : κ, ∑ n : κ,
          (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) *
            η k * (Real.sqrt (η m) * u m) * (Real.sqrt (η n) * u n) := by
  have hsin : ∀ ⦃a b : κ⦄, a ≠ b → Real.sin (Real.pi * (θ a - θ b)) ≠ 0 := fun a b hab ↦
    sin_pi_ne_zero_of_distNearestInt_pos
      ((hθ.1 a).1.trans_le ((le_max_left _ _).trans (hθ.2 hab)))
  set v : κ → ℝ := fun m ↦ Real.sqrt (η m) * u m
  have hlhs : ∑ k : κ, wc_pc_weightedCotOp η θ u k ^ 2 =
      ∑ k : κ, ∑ m : κ, ∑ n : κ,
        (periodicCotKernel θ k m * periodicCotKernel θ k n) * (η k * v m * v n) :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [wc_pc_weightedCotOp]
      rw [mul_pow, Real.sq_sqrt (hθ.1 k).1.le, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
  have h1 : ∑ k : κ, ∑ m : κ, ∑ n : κ,
      (if m = n then periodicCotKernel θ k m ^ 2 else 0) * (η k * v m * v n) =
      ∑ m : κ,
        η m * (∑ k ∈ Finset.univ.erase m, η k * (periodicCotKernel θ k m) ^ 2) * u m ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hvm : ∀ k : κ, periodicCotKernel θ k m ^ 2 * (η k * v m * v m) =
        (η k * periodicCotKernel θ k m ^ 2) * (η m * u m ^ 2) := fun k ↦ by
      dsimp [v]
      rw [show periodicCotKernel θ k m ^ 2 * (η k * (Real.sqrt (η m) * u m) *
            (Real.sqrt (η m) * u m)) =
          (η k * periodicCotKernel θ k m ^ 2) * (Real.sqrt (η m) ^ 2 * u m ^ 2) by ring,
        Real.sq_sqrt (hθ.1 m).1.le]
    simp_rw [hvm, ← Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
      periodicCotKernel_self, zero_pow two_ne_zero, mul_zero, zero_add]
    ring
  have h2 : ∑ k : κ, ∑ m : κ, ∑ n : κ,
      (periodicCotKernel θ m n * (periodicCotKernel θ k m - periodicCotKernel θ k n)) *
        (η k * v m * v n) =
      2 * ∑ m : κ, (∑ k : κ, η k * periodicCotKernel θ k m) * u m * wc_pc_weightedCotOp η θ u m :=
    by
    have hsplit : ∀ k m n : κ,
        (periodicCotKernel θ m n * (periodicCotKernel θ k m - periodicCotKernel θ k n)) *
          (η k * v m * v n) =
        η k * periodicCotKernel θ k m * (periodicCotKernel θ m n * v n * v m) -
          η k * periodicCotKernel θ k n * (periodicCotKernel θ m n * v m * v n) :=
      fun _ _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hterm : ∀ m : κ, v m * (∑ n : κ, periodicCotKernel θ m n * v n) =
        u m * wc_pc_weightedCotOp η θ u m := fun m ↦ by
      dsimp [v, wc_pc_weightedCotOp]
      ring
    have ha : ∑ k : κ, ∑ m : κ, ∑ n : κ,
        η k * periodicCotKernel θ k m * (periodicCotKernel θ m n * v n * v m) =
        ∑ m : κ, (∑ k : κ, η k * periodicCotKernel θ k m) * u m * wc_pc_weightedCotOp η θ u m := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [show (∑ k : κ, η k * periodicCotKernel θ k m) *
          ((∑ n : κ, periodicCotKernel θ m n * v n) * v m) =
        (∑ k : κ, η k * periodicCotKernel θ k m) *
          (v m * ∑ n : κ, periodicCotKernel θ m n * v n) by ring, hterm m, mul_assoc]
    have hb : ∑ k : κ, ∑ m : κ, ∑ n : κ,
        η k * periodicCotKernel θ k n * (periodicCotKernel θ m n * v m * v n) =
        -(∑ n : κ, (∑ k : κ, η k * periodicCotKernel θ k n) * u n * wc_pc_weightedCotOp η θ u n) :=
      by
      have heq : ∀ k m n : κ,
          η k * periodicCotKernel θ k n * (periodicCotKernel θ m n * v m * v n) =
          -(η k * periodicCotKernel θ k n * (periodicCotKernel θ n m * v m * v n)) :=
        fun k m n ↦ by
          rw [periodicCotKernel_swap θ m n]
          ring
      simp_rw [heq, Finset.sum_neg_distrib]
      congr 1
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [show (∑ k : κ, η k * periodicCotKernel θ k n) *
          ((∑ m : κ, periodicCotKernel θ n m * v m) * v n) =
        (∑ k : κ, η k * periodicCotKernel θ k n) *
          (v n * ∑ m : κ, periodicCotKernel θ n m * v m) by ring, hterm n, mul_assoc]
    rw [ha, hb]
    ring
  have h3 : ∑ k : κ, ∑ m : κ, ∑ n : κ,
      (if k = m then periodicCotKernel θ m n ^ 2 else 0) * (η k * v m * v n) =
      ∑ m : κ, ∑ n : κ, η m * periodicCotKernel θ m n ^ 2 * (v m * v n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  have h4 : ∑ k : κ, ∑ m : κ, ∑ n : κ,
      (if k = n then periodicCotKernel θ m n ^ 2 else 0) * (η k * v m * v n) =
      ∑ m : κ, ∑ n : κ, η n * periodicCotKernel θ m n ^ 2 * (v m * v n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  have h34 : ∑ m : κ, ∑ n : κ, η m * periodicCotKernel θ m n ^ 2 * (v m * v n) +
      ∑ m : κ, ∑ n : κ, η n * periodicCotKernel θ m n ^ 2 * (v m * v n) =
      ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
        periodicCotKernel θ m n ^ 2 * (u m * u n) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      dsimp [v]
      rw [Real.sqrt_mul (hθ.1 m).1.le]
      ring
  have h5 : ∑ k : κ, ∑ m : κ, ∑ n : κ,
      (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) * (η k * v m * v n) =
      ∑ k : κ, ∑ m : κ, ∑ n : κ,
        (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) * η k * v m * v n :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfull : ∑ k : κ, ∑ m : κ, ∑ n : κ,
      (periodicCotKernel θ k m * periodicCotKernel θ k n) * (η k * v m * v n) =
      (∑ k, ∑ m, ∑ n, (if m = n then periodicCotKernel θ k m ^ 2 else 0) * (η k * v m * v n)) +
        (∑ k, ∑ m, ∑ n, periodicCotKernel θ m n *
          (periodicCotKernel θ k m - periodicCotKernel θ k n) * (η k * v m * v n)) +
        (∑ k, ∑ m, ∑ n, (if k = m then periodicCotKernel θ m n ^ 2 else 0) * (η k * v m * v n)) +
        (∑ k, ∑ m, ∑ n, (if k = n then periodicCotKernel θ m n ^ 2 else 0) * (η k * v m * v n)) -
        (∑ k, ∑ m, ∑ n, (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) * (η k * v m * v n)) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun n _ ↦ by
        rw [wc_pc_periodicCotKernel_mul_full hsin k m n]
        ring
  rw [hlhs, hfull, h1, h2, h3, h4, h5]
  dsimp only [v] at h34 ⊢
  linarith [h34]

private lemma wc_pc_weighted_cot_quad_le {κ : Type*} [Fintype κ] [DecidableEq κ] {η θ : κ → ℝ}
    (hθ : IsPerIndexSpacedModOne η θ) (u : κ → ℝ) :
    ∑ m : κ, η m * (∑ k ∈ Finset.univ.erase m, η k * (periodicCotKernel θ k m) ^ 2) * u m ^ 2 +
        ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
          (periodicCotKernel θ m n) ^ 2 * (u m * u n) -
        ∑ k : κ, ∑ m : κ, ∑ n : κ,
          (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) *
            η k * (Real.sqrt (η m) * u m) * (Real.sqrt (η n) * u n) ≤
      (3 / 2 : ℝ) ^ 2 * ∑ m : κ, u m ^ 2 := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨p₀⟩⟩
  · simp
  · set E : ℝ := ∑ k : κ, η k
    have hE_pos : 0 < E := Finset.sum_pos (fun k _ ↦ (hθ.1 k).1) ⟨p₀, Finset.mem_univ p₀⟩
    have hE_le_one : E ≤ 1 := sum_le_one_of_isPerIndexSpacedModOne hθ Finset.univ
    set v : κ → ℝ := fun m ↦ Real.sqrt (η m) * u m
    have hv_sq : ∀ m : κ, v m ^ 2 = η m * u m ^ 2 := fun m ↦ by
      dsimp [v]
      rw [mul_pow, Real.sq_sqrt (hθ.1 m).1.le]
    have hdiag : ∑ m : κ, η m * (∑ k ∈ Finset.univ.erase m, η k * (periodicCotKernel θ k m) ^ 2) *
          u m ^ 2 ≤
        (4 / Real.pi ^ 2) * ∑ m : κ, u m ^ 2 -
          (1 / 3) * ∑ m : κ, η m * (E - η m) * u m ^ 2 := by
      have h_each : ∀ m : κ,
          η m * (∑ k ∈ Finset.univ.erase m, η k * (periodicCotKernel θ k m) ^ 2) ≤
            4 / Real.pi ^ 2 - (1 / 3) * (η m * (E - η m)) := fun m ↦ by
        have hrow := weighted_periodicCotKernel_sq_sum_erase_le hθ Finset.univ (Finset.mem_univ m)
        have herase_E : ∑ k ∈ Finset.univ.erase m, η k = E - η m := by
          have hadd := Finset.add_sum_erase Finset.univ η (Finset.mem_univ m)
          dsimp [E]
          linarith
        rw [herase_E] at hrow
        have hmul := mul_le_mul_of_nonneg_left hrow (hθ.1 m).1.le
        have hηm_ne : η m ≠ 0 := (hθ.1 m).1.ne'
        have hsimp : η m * (4 / (Real.pi ^ 2 * η m) - (E - η m) / 3) =
            4 / Real.pi ^ 2 - (1 / 3) * (η m * (E - η m)) := by
          field_simp [hηm_ne, Real.pi_ne_zero]
        rwa [hsimp] at hmul
      have hsum_le := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_right (h_each m) (sq_nonneg (u m))
      refine hsum_le.trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm5_eq : -(∑ k : κ, ∑ m : κ, ∑ n : κ,
          (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) * η k * v m * v n) =
        -E * (∑ m : κ, v m) ^ 2 + 2 * (∑ m : κ, η m * v m) * (∑ n : κ, v n) +
          ∑ m : κ, (E - 2 * η m) * η m * u m ^ 2 := by
      have hinner : ∑ k : κ, ∑ m : κ, ∑ n : κ,
          (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) * η k * v m * v n =
          ∑ m : κ, ∑ n : κ, (if m = n then 0 else (E - η m - η n) * (v m * v n)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hmn : m = n
        · simp [hmn]
        · simp only [hmn, ite_false]
          have hpull : (∑ k : κ,
              (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) * η k * v m * v n) =
              (∑ k : κ, if k ≠ m ∧ k ≠ n then η k else 0) * (v m * v n) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : k ≠ m ∧ k ≠ n
            · simp only [hk.1, hk.2, hmn, ne_eq, not_false_eq_true, and_self, ite_true]
              ring
            · have hk' : ¬ (k ≠ m ∧ k ≠ n ∧ m ≠ n) := fun h ↦ hk ⟨h.1, h.2.1⟩
              simp only [hk, hk', ite_false, zero_mul]
          rw [hpull]
          congr 1
          have hset : Finset.univ.filter (fun k : κ ↦ k ≠ m ∧ k ≠ n) =
              (Finset.univ.erase m).erase n := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            tauto
          rw [← Finset.sum_filter, hset]
          have hn_mem : n ∈ Finset.univ.erase m :=
            Finset.mem_erase.mpr ⟨Ne.symm hmn, Finset.mem_univ n⟩
          have h1 := Finset.add_sum_erase (Finset.univ.erase m) η hn_mem
          have h2 := Finset.add_sum_erase Finset.univ η (Finset.mem_univ m)
          dsimp [E]
          linarith
      have hrow_m : ∀ m : κ, ∑ n : κ, (if m = n then (0 : ℝ) else (E - η m - η n) * (v m * v n)) =
          E * v m * (∑ n : κ, v n) - η m * v m * (∑ n : κ, v n) -
            v m * (∑ n : κ, η n * v n) - (E - 2 * η m) * (η m * u m ^ 2) := fun m ↦ by
        have hpt : ∀ n : κ, (if m = n then (0 : ℝ) else (E - η m - η n) * (v m * v n)) =
            E * v m * v n - η m * v m * v n - v m * (η n * v n) -
              if m = n then (E - 2 * η m) * v n ^ 2 else 0 := fun n ↦ by
          by_cases hmn : m = n
          · subst hmn
            simp only [ite_true]
            ring
          · simp only [hmn, ite_false]
            ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq Finset.univ m (fun n ↦ (E - 2 * η m) * v n ^ 2),
          Finset.mem_univ, ite_true, hv_sq m]
      rw [hinner]
      simp_rw [hrow_m, Finset.sum_sub_distrib]
      have hE_s : ∑ m : κ, E * v m * (∑ n : κ, v n) = E * (∑ m : κ, v m) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      have hA_s1 : ∑ m : κ, η m * v m * (∑ n : κ, v n) =
          (∑ m : κ, η m * v m) * (∑ n : κ, v n) := by rw [← Finset.sum_mul]
      have hA_s2 : ∑ m : κ, v m * (∑ n : κ, η n * v n) =
          (∑ m : κ, η m * v m) * (∑ n : κ, v n) := by
        rw [← Finset.sum_mul, mul_comm]
      have hd_s : ∑ m : κ, (E - 2 * η m) * (η m * u m ^ 2) =
          ∑ m : κ, (E - 2 * η m) * η m * u m ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hE_s, hA_s1, hA_s2, hd_s]
      ring
    have hterm5_le : -(∑ k : κ, ∑ m : κ, ∑ n : κ,
          (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) * η k * v m * v n) ≤
        ∑ m : κ, η m * (E - η m) * u m ^ 2 := by
      set S_v : ℝ := ∑ m : κ, v m
      set A_v : ℝ := ∑ m : κ, η m * v m
      have hquad_S : -E * S_v ^ 2 + 2 * A_v * S_v ≤ A_v ^ 2 / E := by
        have hsq : 0 ≤ E * (S_v - A_v / E) ^ 2 := mul_nonneg hE_pos.le (sq_nonneg _)
        have hid : E * (S_v - A_v / E) ^ 2 = E * S_v ^ 2 - 2 * A_v * S_v + A_v ^ 2 / E := by
          field_simp [hE_pos.ne']
          ring
        linarith
      have hcs_A : A_v ^ 2 ≤ E * ∑ m : κ, η m ^ 2 * u m ^ 2 := by
        have hA_rw : A_v = ∑ m : κ, Real.sqrt (η m) * (η m * u m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            dsimp [v]
            ring
        rw [hA_rw]
        refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
        congr 1
        · exact Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hθ.1 m).1.le
        · exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hAE : A_v ^ 2 / E ≤ ∑ m : κ, η m ^ 2 * u m ^ 2 := by
        rw [div_le_iff₀ hE_pos, mul_comm]
        exact hcs_A
      have hcomb_m : ∑ m : κ, η m ^ 2 * u m ^ 2 + ∑ m : κ, (E - 2 * η m) * η m * u m ^ 2 =
          ∑ m : κ, η m * (E - η m) * u m ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm5_eq]
      linarith
    have h15 : ∑ m : κ, η m * (∑ k ∈ Finset.univ.erase m, η k * (periodicCotKernel θ k m) ^ 2) *
          u m ^ 2 -
        ∑ k : κ, ∑ m : κ, ∑ n : κ,
          (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) * η k * v m * v n ≤
        (4 / Real.pi ^ 2 + 1 / 6) * ∑ m : κ, u m ^ 2 := by
      have h23 : (2 / 3 : ℝ) * ∑ m : κ, η m * (E - η m) * u m ^ 2 ≤
          (1 / 6 : ℝ) * ∑ m : κ, u m ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hle1 : η m * (E - η m) ≤ η m * (1 - η m) :=
          mul_le_mul_of_nonneg_left (by linarith) (hθ.1 m).1.le
        have hquarter : η m * (E - η m) ≤ 1 / 4 := by nlinarith [sq_nonneg (η m - 1 / 2)]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith [hdiag, hterm5_le, h23]
    let ua : κ → ℝ := fun m ↦ |u m|
    have hua_nn : ∀ m : κ, 0 ≤ ua m := fun m ↦ abs_nonneg _
    have hua_sq : ∑ m : κ, ua m ^ 2 = ∑ m : κ, u m ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ sq_abs (u m)
    have hneg_spaced : IsPerIndexSpacedModOne η (-θ) := ⟨hθ.1, fun a b hab ↦ by
      simpa only [Pi.neg_apply, show -θ a - -θ b = -(θ a - θ b) by ring,
        distNearestInt_neg] using hθ.2 hab⟩
    have hoff_abs : ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
          (periodicCotKernel θ m n) ^ 2 * (u m * u n) ≤
        2 * ∑ m : κ, ∑ n : κ, η m * Real.sqrt (η m * η n) *
          (periodicCotKernel θ m n) ^ 2 * (ua m * ua n) := by
      have h1 : ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
            (periodicCotKernel θ m n) ^ 2 * (u m * u n) ≤
          ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
            (periodicCotKernel θ m n) ^ 2 * (ua m * ua n) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left ((le_abs_self (u m * u n)).trans_eq (abs_mul (u m) (u n)))
            (mul_nonneg (mul_nonneg (add_nonneg (hθ.1 m).1.le (hθ.1 n).1.le) (Real.sqrt_nonneg _))
              (sq_nonneg _))
      have hsp : ∀ m n : κ, (η m + η n) * Real.sqrt (η m * η n) *
            (periodicCotKernel θ m n) ^ 2 * (ua m * ua n) =
          η m * Real.sqrt (η m * η n) * (periodicCotKernel θ m n) ^ 2 * (ua m * ua n) +
            η n * Real.sqrt (η m * η n) * (periodicCotKernel θ m n) ^ 2 * (ua m * ua n) :=
        fun _ _ ↦ by ring
      refine h1.trans_eq ?_
      simp_rw [hsp, Finset.sum_add_distrib]
      have hsw : ∑ m : κ, ∑ n : κ, η n * Real.sqrt (η m * η n) *
            (periodicCotKernel θ m n) ^ 2 * (ua m * ua n) =
          ∑ n : κ, ∑ m : κ, η n * Real.sqrt (η n * η m) *
            (periodicCotKernel θ n m) ^ 2 * (ua n * ua m) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
          rw [mul_comm (η m) (η n), periodicCotKernel_swap θ m n, neg_sq]
          ring
      rw [hsw]
      ring
    have hsplit_half : ∑ m : κ, ∑ n : κ, η m * Real.sqrt (η m * η n) *
          (periodicCotKernel θ m n) ^ 2 * (ua m * ua n) =
        ∑ pq ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun pq : κ × κ ↦ pq.1 ≠ pq.2 ∧ 0 < Int.fract (θ pq.2 - θ pq.1) ∧
            Int.fract (θ pq.2 - θ pq.1) < 1 / 2),
          η pq.1 * Real.sqrt (η pq.1 * η pq.2) * (periodicCotKernel θ pq.1 pq.2) ^ 2 *
            (ua pq.1 * ua pq.2) +
        ∑ pq ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun pq : κ × κ ↦ pq.1 ≠ pq.2 ∧ 0 < Int.fract ((-θ) pq.2 - (-θ) pq.1) ∧
            Int.fract ((-θ) pq.2 - (-θ) pq.1) < 1 / 2),
          η pq.1 * Real.sqrt (η pq.1 * η pq.2) * (periodicCotKernel (-θ) pq.1 pq.2) ^ 2 *
            (ua pq.1 * ua pq.2) := by
      rw [← Finset.sum_product', Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      simp only [periodicCotKernel_neg, neg_sq]
      by_cases hne : pq.1 = pq.2
      · rw [hne, periodicCotKernel_self, zero_pow two_ne_zero]
        simp
      · set Δ : ℝ := Int.fract (θ pq.2 - θ pq.1)
        have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
          have hint : θ pq.1 - θ pq.2 = ((-⌊θ pq.2 - θ pq.1⌋ : ℤ) : ℝ) := by
            have hsf := Int.self_sub_floor (θ pq.2 - θ pq.1)
            rw [show Int.fract (θ pq.2 - θ pq.1) = 0 from h0] at hsf
            push_cast
            linarith
          have hs := ((le_max_left _ _).trans (hθ.2 hne)).trans
            (wc_pc_distNearestInt_le_abs_sub_int (θ pq.1 - θ pq.2) (-⌊θ pq.2 - θ pq.1⌋))
          rw [hint, sub_self, abs_zero] at hs
          linarith [(hθ.1 pq.1).1]
        have hΔ_pos : 0 < Δ := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hΔ_ne)
        have hΔ_lt1 : Δ < 1 := Int.fract_lt_one _
        have hneg_fract : Int.fract ((-θ) pq.2 - (-θ) pq.1) = 1 - Δ := by
          rw [Pi.neg_apply, Pi.neg_apply, show -θ pq.2 - -θ pq.1 = -(θ pq.2 - θ pq.1) by ring,
            Int.fract_neg hΔ_ne]
        rw [hneg_fract]
        rcases lt_trichotomy Δ (1 / 2) with hlt | heq | hgt
        · rw [ite_eq_left ⟨hne, hΔ_pos, hlt⟩, ite_eq_right (fun h ↦ by linarith [h.2.2]),
            add_zero]
        · have hcot0 : periodicCotKernel θ pq.1 pq.2 = 0 := by
            set k : ℤ := -⌊θ pq.2 - θ pq.1⌋
            have hsf := Int.self_sub_floor (θ pq.2 - θ pq.1)
            rw [show Int.fract (θ pq.2 - θ pq.1) = 1 / 2 from heq] at hsf
            have hθ_eq : θ pq.1 - θ pq.2 = -(1 / 2) - (⌊θ pq.2 - θ pq.1⌋ : ℝ) := by linarith
            have hpi : Real.pi * (θ pq.1 - θ pq.2) = -(Real.pi / 2) + (k : ℤ) * Real.pi := by
              rw [hθ_eq]
              dsimp [k]
              push_cast
              ring
            rw [periodicCotKernel_of_ne θ hne, hpi, Real.cos_add_int_mul_pi,
              Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_div]
          rw [ite_eq_right (fun h ↦ by linarith [h.2.2]),
            ite_eq_right (fun h ↦ by linarith [h.2.2]), hcot0, zero_pow two_ne_zero]
          ring
        · rw [ite_eq_right (fun h ↦ by linarith [h.2.2]),
            ite_eq_left ⟨hne, by linarith, by linarith⟩, zero_add]
    have hup1 := wc_pc_periodic_offDiag_pos_fract_le hθ hua_nn
    have hup2 := wc_pc_periodic_offDiag_pos_fract_le hneg_spaced hua_nn
    rw [hua_sq] at hup1 hup2
    have hoff_bound : ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
          (periodicCotKernel θ m n) ^ 2 * (u m * u n) ≤
        (800 / (49 * Real.pi ^ 2)) * ∑ m : κ, u m ^ 2 := by
      rw [hsplit_half] at hoff_abs
      exact hoff_abs.trans ((mul_le_mul_of_nonneg_left (add_le_add hup1 hup2)
        zero_le_two).trans_eq (by ring))
    have hconst_le : 4 / Real.pi ^ 2 + 1 / 6 + 800 / (49 * Real.pi ^ 2) ≤ (3 / 2 : ℝ) ^ 2 := by
      have hpi_sq : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
        pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2
      have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      rw [show 4 / Real.pi ^ 2 + 1 / 6 + 800 / (49 * Real.pi ^ 2) =
        996 / (49 * Real.pi ^ 2) + 1 / 6 by ring]
      have hfrac : 996 / (49 * Real.pi ^ 2) ≤ 25 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      norm_num
      linarith
    dsimp only [v] at h15
    calc ∑ m : κ, η m * (∑ k ∈ Finset.univ.erase m, η k * (periodicCotKernel θ k m) ^ 2) *
            u m ^ 2 +
          ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
            (periodicCotKernel θ m n) ^ 2 * (u m * u n) -
          ∑ k : κ, ∑ m : κ, ∑ n : κ,
            (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) *
              η k * (Real.sqrt (η m) * u m) * (Real.sqrt (η n) * u n)
        = (∑ m : κ, η m * (∑ k ∈ Finset.univ.erase m, η k * (periodicCotKernel θ k m) ^ 2) *
            u m ^ 2 -
          ∑ k : κ, ∑ m : κ, ∑ n : κ,
            (if k ≠ m ∧ k ≠ n ∧ m ≠ n then (1 : ℝ) else 0) *
              η k * (Real.sqrt (η m) * u m) * (Real.sqrt (η n) * u n)) +
          ∑ m : κ, ∑ n : κ, (η m + η n) * Real.sqrt (η m * η n) *
            (periodicCotKernel θ m n) ^ 2 * (u m * u n) := by ring
      _ ≤ (4 / Real.pi ^ 2 + 1 / 6) * ∑ m : κ, u m ^ 2 +
            (800 / (49 * Real.pi ^ 2)) * ∑ m : κ, u m ^ 2 := add_le_add h15 hoff_bound
      _ = (4 / Real.pi ^ 2 + 1 / 6 + 800 / (49 * Real.pi ^ 2)) * ∑ m : κ, u m ^ 2 := by ring
      _ ≤ (3 / 2 : ℝ) ^ 2 * ∑ m : κ, u m ^ 2 :=
          mul_le_mul_of_nonneg_right hconst_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma wc_pc_sum_weightedCotOp_sq_le {κ : Type*} [Fintype κ] {η θ : κ → ℝ}
    (hθ : IsPerIndexSpacedModOne η θ) (u : κ → ℝ) :
    ∑ k : κ, wc_pc_weightedCotOp η θ u k ^ 2 ≤ (3 / 2 : ℝ) ^ 2 * ∑ m : κ, u m ^ 2 := by
  classical
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨i₀⟩⟩
  · simp
  · set S : Set (κ → ℝ) := {v : κ → ℝ | ∑ n : κ, v n ^ 2 = 1}
    set Q : (κ → ℝ) → ℝ := fun v ↦ ∑ k : κ, wc_pc_weightedCotOp η θ v k ^ 2
    set Nrm : (κ → ℝ) → ℝ := fun v ↦ ∑ n : κ, v n ^ 2
    have hS_sub : S ⊆ Metric.closedBall (0 : κ → ℝ) 1 := fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)).trans_eq hv
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hS_compact : IsCompact S := (isCompact_closedBall (0 : κ → ℝ) 1).of_isClosed_subset
      (isClosed_singleton.preimage (show Continuous Nrm by
        dsimp [Nrm]
        fun_prop)) hS_sub
    obtain ⟨u₀, hu₀_norm, hu₀_max⟩ := hS_compact.exists_isMaxOn
      ⟨fun i ↦ if i = i₀ then 1 else 0, by simp [S]⟩
      (show Continuous Q by
        simp only [Q, wc_pc_weightedCotOp]
        fun_prop).continuousOn
    have hall : ∀ v : κ → ℝ, Q v ≤ Q u₀ * Nrm v := fun v ↦ by
      by_cases hNv : Nrm v = 0
      · have hv0 : ∀ i, v i = 0 := fun i ↦
          (Finset.sum_sq_eq_zero_iff Finset.univ v).mp hNv i (Finset.mem_univ i)
        simp [Q, wc_pc_weightedCotOp, hv0, hNv]
      · have hNv_pos : 0 < Nrm v :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hNv)
        set c : ℝ := (Real.sqrt (Nrm v))⁻¹
        have hc2 : c ^ 2 = (Nrm v)⁻¹ := by simp [c, Real.sq_sqrt hNv_pos.le]
        have hQv' : Q (c • v) ≤ Q u₀ := hu₀_max (by
          change ∑ n : κ, (c * v n) ^ 2 = 1
          simp_rw [mul_pow, ← Finset.mul_sum]
          change c ^ 2 * Nrm v = 1
          rw [hc2, inv_mul_cancel₀ hNv])
        rw [show Q (c • v) = c ^ 2 * Q v by
          simp_rw [Q, wc_pc_weightedCotOp_smul, mul_pow, ← Finset.mul_sum],
          hc2, inv_mul_eq_div, div_le_iff₀ hNv_pos] at hQv'
        exact hQv'
    let μSq : ℝ := Q u₀
    have hμSq_nn : 0 ≤ μSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hu₀_eq : Q u₀ = μSq * Nrm u₀ := by
      dsimp [μSq, Nrm]
      rw [hu₀_norm, mul_one]
    have hadj : ∀ x y : κ → ℝ, ∑ k : κ, wc_pc_weightedCotOp η θ x k * wc_pc_weightedCotOp η θ y k =
        -(∑ n : κ, wc_pc_weightedCotOp η θ (wc_pc_weightedCotOp η θ x) n * y n) := fun x y ↦ by
      have hexp : ∀ k : κ, wc_pc_weightedCotOp η θ x k * wc_pc_weightedCotOp η θ y k =
          ∑ n : κ, wc_pc_weightedCotOp η θ x k *
            (Real.sqrt (η k) * periodicCotKernel θ k n * Real.sqrt (η n) * y n) := fun k ↦ by
        rw [show wc_pc_weightedCotOp η θ y k =
          Real.sqrt (η k) * ∑ n : κ, periodicCotKernel θ k n * (Real.sqrt (η n) * y n) from rfl,
          Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap : ∀ n : κ, ∑ k : κ, wc_pc_weightedCotOp η θ x k *
          (Real.sqrt (η k) * periodicCotKernel θ k n * Real.sqrt (η n) * y n) =
          -(wc_pc_weightedCotOp η θ (wc_pc_weightedCotOp η θ x) n * y n) := fun n ↦ by
        rw [show wc_pc_weightedCotOp η θ (wc_pc_weightedCotOp η θ x) n =
          Real.sqrt (η n) * ∑ k : κ,
            periodicCotKernel θ n k * (Real.sqrt (η k) * wc_pc_weightedCotOp η θ x k) from rfl,
          Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [periodicCotKernel_swap θ n k]
          ring
      simp_rw [hswap, Finset.sum_neg_distrib]
    have hquad : ∀ y : κ → ℝ,
        ∑ k : κ, wc_pc_weightedCotOp η θ u₀ k * wc_pc_weightedCotOp η θ y k -
          μSq * ∑ n : κ, u₀ n * y n = 0 := fun y ↦ by
      set a : ℝ := ∑ k : κ, wc_pc_weightedCotOp η θ u₀ k * wc_pc_weightedCotOp η θ y k -
        μSq * ∑ n : κ, u₀ n * y n
      set b : ℝ := μSq * Nrm y - Q y
      have hineq : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b := fun t ↦ by
        have hsq (p q : ℝ) : (p + t * q) ^ 2 = p ^ 2 + 2 * t * (p * q) + t ^ 2 * q ^ 2 := by ring
        have hpert := hall (u₀ + t • y)
        have hQt : Q (u₀ + t • y) = Q u₀ +
            2 * t * (∑ k, wc_pc_weightedCotOp η θ u₀ k * wc_pc_weightedCotOp η θ y k) +
              t ^ 2 * Q y := by
          simp_rw [Q, wc_pc_weightedCotOp_add, wc_pc_weightedCotOp_smul, hsq,
            Finset.sum_add_distrib, ← Finset.mul_sum]
        have hNt : Nrm (u₀ + t • y) = Nrm u₀ + 2 * t * (∑ n, u₀ n * y n) + t ^ 2 * Nrm y := by
          simp_rw [Nrm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [hQt, hNt, show Q u₀ * (Nrm u₀ + 2 * t * (∑ n, u₀ n * y n) + t ^ 2 * Nrm y) =
          μSq * Nrm u₀ + 2 * t * (μSq * ∑ n, u₀ n * y n) + t ^ 2 * (μSq * Nrm y) by
            dsimp [μSq]
            ring, ← hu₀_eq] at hpert
        dsimp [a, b]
        linarith
      by_contra ha0
      have hb1 : 0 < b + 1 := by linarith [sub_nonneg.mpr (hall y)]
      have hmul := mul_le_mul_of_nonneg_right (hineq (a / (b + 1))) (sq_nonneg (b + 1))
      field_simp [hb1.ne'] at hmul
      nlinarith [sq_pos_of_ne_zero ha0, sub_nonneg.mpr (hall y)]
    set z₀ : κ → ℝ := fun n ↦ -(wc_pc_weightedCotOp η θ (wc_pc_weightedCotOp η θ u₀) n + μSq * u₀ n)
    have hz₀ := hquad z₀
    rw [hadj u₀ z₀, show -(∑ n, wc_pc_weightedCotOp η θ (wc_pc_weightedCotOp η θ u₀) n * z₀ n) -
      μSq * ∑ n, u₀ n * z₀ n = ∑ n, z₀ n ^ 2 by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by
          dsimp [z₀]
          ring] at hz₀
    have heig : ∀ n : κ, wc_pc_weightedCotOp η θ (wc_pc_weightedCotOp η θ u₀) n = -(μSq * u₀ n) :=
      fun n ↦ by
        have hn := (Finset.sum_sq_eq_zero_iff Finset.univ z₀).mp hz₀ n (Finset.mem_univ n)
        dsimp [z₀] at hn
        linarith
    let v₀ : κ → ℝ := wc_pc_weightedCotOp η θ u₀
    have hQv₀ : Q v₀ = μSq ^ 2 := by
      dsimp [Q, v₀]
      simp_rw [heig, neg_sq, mul_pow, ← Finset.mul_sum]
      rw [hu₀_norm, mul_one]
    let C : ℝ := ∑ m : κ, (∑ k : κ, η k * periodicCotKernel θ k m) * u₀ m * v₀ m
    have hC_v₀ : ∑ m : κ, (∑ k : κ, η k * periodicCotKernel θ k m) * v₀ m *
        wc_pc_weightedCotOp η θ v₀ m = -μSq * C := by
      dsimp [C, v₀]
      simp_rw [heig]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hp_u₀ := wc_pc_weighted_cot_preissmann hθ u₀
    have hp_v₀ := wc_pc_weighted_cot_preissmann hθ v₀
    have hQ_u₀ := wc_pc_weighted_cot_quad_le hθ u₀
    have hQ_v₀ := wc_pc_weighted_cot_quad_le hθ v₀
    change Nrm u₀ = 1 at hu₀_norm
    rw [show ∑ k, wc_pc_weightedCotOp η θ u₀ k ^ 2 = μSq from rfl] at hp_u₀
    rw [show ∑ k, wc_pc_weightedCotOp η θ v₀ k ^ 2 = μSq ^ 2 from hQv₀, hC_v₀] at hp_v₀
    rw [show ∑ m, u₀ m ^ 2 = 1 from hu₀_norm, mul_one] at hQ_u₀
    rw [show ∑ m, v₀ m ^ 2 = μSq from rfl] at hQ_v₀
    have hu_ineq : μSq - 2 * C ≤ (3 / 2 : ℝ) ^ 2 := by linarith
    have hv_ineq : μSq ^ 2 + 2 * μSq * C ≤ (3 / 2 : ℝ) ^ 2 * μSq := by linarith
    have hμSq_le : μSq ≤ (3 / 2 : ℝ) ^ 2 := by
      by_cases h0 : μSq = 0
      · rw [h0]
        norm_num
      · nlinarith [mul_le_mul_of_nonneg_left hu_ineq hμSq_nn, lt_of_le_of_ne hμSq_nn (Ne.symm h0)]
    exact (hall u).trans (mul_le_mul_of_nonneg_right hμSq_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma wc_pc_sum_weightedCotComplexOp_sq_le {κ : Type*} [Fintype κ] {η θ : κ → ℝ}
    (hθ : IsPerIndexSpacedModOne η θ) (z : κ → ℂ) :
    ∑ k : κ, ‖(Real.sqrt (η k) : ℂ) *
        ∑ m : κ, (periodicCotKernel θ k m : ℂ) * ((Real.sqrt (η m) : ℂ) * z m)‖ ^ 2 ≤
      (3 / 2 : ℝ) ^ 2 * ∑ m : κ, ‖z m‖ ^ 2 := by
  let Wz : κ → ℂ := fun k ↦ (Real.sqrt (η k) : ℂ) *
    ∑ m : κ, (periodicCotKernel θ k m : ℂ) * ((Real.sqrt (η m) : ℂ) * z m)
  have hre : ∀ k : κ, (Wz k).re = wc_pc_weightedCotOp η θ (fun m ↦ (z m).re) k := fun k ↦ by
    dsimp [Wz, wc_pc_weightedCotOp]
    simp [Complex.mul_re]
  have him : ∀ k : κ, (Wz k).im = wc_pc_weightedCotOp η θ (fun m ↦ (z m).im) k := fun k ↦ by
    dsimp [Wz, wc_pc_weightedCotOp]
    simp [Complex.mul_im]
  change ∑ k : κ, ‖Wz k‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 * ∑ m : κ, ‖z m‖ ^ 2
  simp_rw [Complex.sq_norm, Complex.normSq_apply, ← sq, hre, him, Finset.sum_add_distrib, mul_add]
  exact add_le_add (wc_pc_sum_weightedCotOp_sq_le hθ _) (wc_pc_sum_weightedCotOp_sq_le hθ _)

/-- **Weighted periodic cotangent Hilbert inequality** (Montgomery–Vaughan 1973; Preissmann 1984):
for any per-index modulo-`1` spaced family `(η, θ)`, finite index set `R`, and `u, v : ι → ℂ`,
the off-diagonal cotangent form is bounded by
`(3 / 2) * (∑_{r ∈ R} η_r⁻¹ ‖u_r‖²)^{1/2} * (∑_{s ∈ R} η_s⁻¹ ‖v_s‖²)^{1/2}`. -/
theorem weighted_periodic_cotangent_hilbert_le {ι : Type*} [DecidableEq ι]
    {η θ : ι → ℝ} (hθ : IsPerIndexSpacedModOne η θ) (R : Finset ι) (u v : ι → ℂ) :
    ‖∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (v s) * (periodicCotKernel θ r s : ℂ)‖ ≤
      (3 / 2 : ℝ) * (∑ r ∈ R, (η r)⁻¹ * ‖u r‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ s ∈ R, (η s)⁻¹ * ‖v s‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let κ := {r // r ∈ R}
  let η' : κ → ℝ := fun p ↦ η p.1
  let θ' : κ → ℝ := fun p ↦ θ p.1
  have hθ' : IsPerIndexSpacedModOne η' θ' := ⟨fun p ↦ hθ.1 p.1, fun p q hpq ↦
    hθ.2 (fun h ↦ hpq (Subtype.ext h))⟩
  let x : κ → ℂ := fun p ↦ u p.1 / (Real.sqrt (η' p) : ℂ)
  let y : κ → ℂ := fun q ↦ star (v q.1) / (Real.sqrt (η' q) : ℂ)
  let Wy : κ → ℂ := fun p ↦ (Real.sqrt (η' p) : ℂ) *
    ∑ q : κ, (periodicCotKernel θ' p q : ℂ) * ((Real.sqrt (η' q) : ℂ) * y q)
  have hWy_sq : ∑ p : κ, ‖Wy p‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 * ∑ q : κ, ‖y q‖ ^ 2 :=
    wc_pc_sum_weightedCotComplexOp_sq_le hθ' y
  have hx_sq : ∑ p : κ, ‖x p‖ ^ 2 = ∑ r ∈ R, (η r)⁻¹ * ‖u r‖ ^ 2 := by
    dsimp only [x, η']
    rw [Finset.univ_eq_attach, Finset.sum_attach R (fun r ↦ ‖u r / (Real.sqrt (η r) : ℂ)‖ ^ 2)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (hθ.1 r).1.le, div_eq_inv_mul]
  have hy_sq : ∑ q : κ, ‖y q‖ ^ 2 = ∑ s ∈ R, (η s)⁻¹ * ‖v s‖ ^ 2 := by
    dsimp only [y, η']
    rw [Finset.univ_eq_attach,
      Finset.sum_attach R (fun s ↦ ‖star (v s) / (Real.sqrt (η s) : ℂ)‖ ^ 2)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (hθ.1 s).1.le, div_eq_inv_mul]
  have hlhs_eq : ∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (v s) * (periodicCotKernel θ r s : ℂ) =
      ∑ p : κ, x p * Wy p := by
    have hfull : ∑ r ∈ R, ∑ s ∈ R.erase r, u r * star (v s) * (periodicCotKernel θ r s : ℂ) =
        ∑ r ∈ R, ∑ s ∈ R, u r * star (v s) * (periodicCotKernel θ r s : ℂ) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [← Finset.add_sum_erase R _ hr, periodicCotKernel_self, Complex.ofReal_zero,
          mul_zero, zero_add]
    rw [hfull]
    symm
    have hp_coe : ∀ p q : κ, periodicCotKernel θ' p q = periodicCotKernel θ p.1 q.1 :=
      fun p q ↦ by
        by_cases h : p = q
        · rw [h, periodicCotKernel_self, periodicCotKernel_self]
        · have h1 : p.1 ≠ q.1 := fun hc ↦ h (Subtype.ext hc)
          rw [periodicCotKernel_of_ne θ' h, periodicCotKernel_of_ne θ h1]
    have hsum_R : ∀ g : ι → ℂ, ∑ p : κ, g p.1 = ∑ r ∈ R, g r := fun g ↦ by
      rw [Finset.univ_eq_attach]
      exact R.sum_attach g
    dsimp only [x, Wy, y, η']
    simp_rw [hp_coe]
    rw [hsum_R (fun r ↦ (u r / (Real.sqrt (η r) : ℂ)) *
      ((Real.sqrt (η r) : ℂ) * ∑ q : κ, (periodicCotKernel θ r q.1 : ℂ) *
        ((Real.sqrt (η q.1) : ℂ) * (star (v q.1) / (Real.sqrt (η q.1) : ℂ)))))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hsum_R (fun s ↦ (periodicCotKernel θ r s : ℂ) *
      ((Real.sqrt (η s) : ℂ) * (star (v s) / (Real.sqrt (η s) : ℂ)))),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsr : (Real.sqrt (η r) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hθ.1 r).1).ne'
    have hss : (Real.sqrt (η s) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hθ.1 s).1).ne'
    field_simp [hsr, hss]
  have htri : ‖∑ p : κ, x p * Wy p‖ ≤ ∑ p : κ, ‖x p‖ * ‖Wy p‖ :=
    (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
  have hAx : 0 ≤ ∑ p : κ, ‖x p‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBy : 0 ≤ ∑ q : κ, ‖y q‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : (∑ p : κ, ‖x p‖ * ‖Wy p‖) ^ 2 ≤
      ((3 / 2 : ℝ) * Real.sqrt (∑ p : κ, ‖x p‖ ^ 2) * Real.sqrt (∑ q : κ, ‖y q‖ ^ 2)) ^ 2 := by
    calc (∑ p : κ, ‖x p‖ * ‖Wy p‖) ^ 2
        ≤ (∑ p : κ, ‖x p‖ ^ 2) * ∑ p : κ, ‖Wy p‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ p : κ, ‖x p‖ ^ 2) * ((3 / 2 : ℝ) ^ 2 * ∑ q : κ, ‖y q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hWy_sq hAx
      _ = ((3 / 2 : ℝ) * Real.sqrt (∑ p : κ, ‖x p‖ ^ 2) * Real.sqrt (∑ q : κ, ‖y q‖ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hAx, Real.sq_sqrt hBy]
          ring
  rw [hlhs_eq, ← hx_sq, ← hy_sq]
  simp only [← Real.sqrt_eq_rpow]
  exact htri.trans ((Real.le_sqrt_of_sq_le hprod).trans_eq (Real.sqrt_sq (by positivity)))

end PaperLib.NumberTheory.Sieve.ProgressionSieve
