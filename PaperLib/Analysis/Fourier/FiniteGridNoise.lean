/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import PaperLib.Analysis.Fourier.GridHypercontractivity
public import PaperLib.Probability.Concentration.HypergeometricConvex

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Noise Small-Set Expansion on Finite Cyclic Grids

This module establishes small-set expansion for spherical (fixed-Hamming-weight) noise over
`Fin n → ZMod s`, both for `s ≥ 3` (via Hoeffding's hypergeometric concentration and reduction to
Bernoulli noise hypercontractivity) and for the Boolean cube `s = 2` (via disjoint-pair parity
cancellation and sign-flip spectral duality), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FourierAnalysis.hammingSphere`, `PaperLib.FourierAnalysis.sphericalSetCorr`: exact
  Hamming sphere `{y : Fin n → ZMod s | gridWeight y = w}` and spherical-noise set correlation
  `Pr_{x ~ ZMod s^n, y ~ S_{w/n}(x)}[x ∈ A ∧ y ∈ A]`.

## Main results

- `PaperLib.FourierAnalysis.sphericalSetCorr_eq_sum_fourierCoeff`: Fourier diagonalization of
  spherical set correlation with hypergeometric character eigenvalues.
- `PaperLib.FourierAnalysis.spherical_small_set_expansion_ge_three`: spherical small-set expansion
  `Pr[x ∈ A ∧ y ∈ A] ≤ 2 * δ ^ (1 + 1 / (2 ^ 14 * log₂ s))` for `s ≥ 3` and `w / n ∈ [1/32, 1]`.
- `PaperLib.FourierAnalysis.spherical_small_set_expansion_two`: spherical small-set expansion on the
  Boolean cube `s = 2` for `w / n ∈ [1/32, 31/32]`.

## References

- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  doi:10.1017/CBO9781139814782.
- Y. Polyanskiy, *Hypercontractivity of spherical averages in Hamming space*, SIAM Journal on
  Discrete Mathematics **33** (2019), no. 2, 731–754, doi:10.1137/17M1133451.

## Tags

spherical noise, small-set expansion, Hamming sphere, hypergeometric concentration
-/

public section

noncomputable section

open Finset PaperLib.ProbabilityTheory
open scoped BigOperators

namespace PaperLib.FourierAnalysis

/-- Exact Hamming sphere `{y : Fin n → ZMod s | gridWeight y = w}` of radius `w`. -/
@[expose]
def hammingSphere {s n : ℕ} [NeZero s] (w : ℕ) : Finset (Fin n → ZMod s) :=
  by classical exact Finset.univ.filter fun y ↦ gridWeight y = w

/-- Spherical noise correlation `Pr_{x ~ ZMod s^n, y ~ hammingSphere w}[x ∈ A ∧ x + y ∈ A]` for
`w ≤ n` and `s ≥ 2`. -/
def sphericalSetCorr {s n : ℕ} [NeZero s] (w : ℕ) (A : Finset (Fin n → ZMod s)) : ℝ :=
  (1 / ((s : ℝ) ^ n)) * (1 / ((hammingSphere (s := s) (n := n) w).card : ℝ)) *
    ∑ x : Fin n → ZMod s, ∑ y ∈ hammingSphere w,
      if x ∈ A ∧ x + y ∈ A then (1 : ℝ) else 0

/-- Explicit double-sum formula for `sphericalSetCorr w A`. -/
theorem sphericalSetCorr_eq_sum {s n : ℕ} [NeZero s] (w : ℕ) (A : Finset (Fin n → ZMod s)) :
    sphericalSetCorr w A =
      (1 / ((s : ℝ) ^ n)) * (1 / ((hammingSphere (s := s) (n := n) w).card : ℝ)) *
        ∑ x : Fin n → ZMod s, ∑ y ∈ hammingSphere w,
          if x ∈ A ∧ x + y ∈ A then (1 : ℝ) else 0 := by
  unfold sphericalSetCorr; rfl

private lemma powersetCard_univ_card_pos {n w : ℕ} (hw : w ≤ n) :
    (0 : ℝ) < (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) := by
  have hI₀ : Finset.image (Fin.castLE hw) Finset.univ ∈
      (Finset.univ : Finset (Fin n)).powersetCard w := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]
  exact_mod_cast Finset.card_pos.mpr ⟨_, hI₀⟩

private lemma hammingSphere_nonempty {s n w : ℕ} [NeZero s] (hs : 2 ≤ s) (hw : w ≤ n) :
    (hammingSphere (s := s) (n := n) w).Nonempty := by
  classical
  let y₀ : Fin n → ZMod s := fun i ↦ if i.1 < w then 1 else 0
  have h1_ne : (1 : ZMod s) ≠ 0 := by
    intro h0
    have := ZMod.val_one'' (by omega : s ≠ 1)
    rw [h0, ZMod.val_zero] at this
    omega
  refine ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [gridWeight_eq_card_filter]
  have heq : (Finset.univ.filter fun i : Fin n ↦ y₀ i ≠ 0) =
      Finset.image (Fin.castLE hw) Finset.univ := by
    ext i
    simp only [y₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      by_cases hlt : i.1 < w
      · exact ⟨⟨i.1, hlt⟩, by ext; rfl⟩
      · simp [hlt] at h
    · rintro ⟨j, rfl⟩
      simp [j.2, h1_ne]
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]

/-- Fourier representation of `sphericalSetCorr` and exact spherical character eigenvalue
`(1 / |PW|) ∑_{I ∈ PW} (-1 / (s - 1)) ^ |supp(α) ∩ I|`. -/
theorem sphericalSetCorr_eq_sum_fourierCoeff {s n w : ℕ} [NeZero s] (hs : 2 ≤ s) (hw : w ≤ n)
    (A : Finset (Fin n → ZMod s)) :
    sphericalSetCorr w A =
      ∑ α : Fin n → ZMod s,
        ‖gridFourierCoeff (fun x ↦ if x ∈ A then (1 : ℂ) else 0) α‖ ^ 2 *
          ((1 / (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ)) *
            ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
              (-1 / ((s : ℝ) - 1)) ^ ((gridSupport α ∩ I).card)) := by
  classical
  let PW := (Finset.univ : Finset (Fin n)).powersetCard w
  let f : (Fin n → ZMod s) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  let fc : (Fin n → ZMod s) → ℂ := fun x ↦ (f x : ℂ)
  have hfc_eq : fc = fun x ↦ if x ∈ A then (1 : ℂ) else 0 := by
    ext x; dsimp [fc, f]; split_ifs <;> simp
  rw [← hfc_eq]
  have hind : ∀ x y : Fin n → ZMod s,
      (if x ∈ A ∧ x + y ∈ A then (1 : ℝ) else 0) = f x * f (x + y) := by
    intro x y; dsimp [f]; by_cases h1 : x ∈ A <;> by_cases h2 : x + y ∈ A <;> simp [h1, h2]
  let S_nz : Finset (ZMod s) := Finset.univ.filter fun b : ZMod s ↦ b ≠ 0
  have hSnz_card : S_nz.card = s - 1 := by
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod s)))
      (p := fun b : ZMod s ↦ b ≠ 0)
    have hc0 : (Finset.univ.filter fun b : ZMod s ↦ ¬ b ≠ 0).card = 1 := by
      have : (Finset.univ.filter fun b : ZMod s ↦ ¬ b ≠ 0) = {0} := by ext b; simp
      rw [this, Finset.card_singleton]
    rw [hc0, Finset.card_univ, ZMod.card] at hc
    have hc' : S_nz.card + 1 = s := hc
    omega
  have hfiber_sum : ∀ (g : (Fin n → ZMod s) → ℂ),
      ∑ y ∈ hammingSphere w, g y =
        ∑ I ∈ PW, ∑ μ : I → S_nz,
          g (fun i ↦ if hi : i ∈ I then (μ ⟨i, hi⟩).1 else 0) := by
    intro g
    have hmaps : ∀ y ∈ hammingSphere (s := s) (n := n) w, gridSupport y ∈ PW := by
      intro y hy
      have hw_y : gridWeight y = w := (Finset.mem_filter.mp hy).2
      rw [gridWeight_eq_card_gridSupport] at hw_y
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw_y⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    symm
    refine Finset.sum_bij (fun (μ : I → S_nz) _ ↦ fun i ↦ if hi : i ∈ I then (μ ⟨i, hi⟩).1 else 0)
      (fun μ _ ↦ ?_)
      (fun μ₁ _ μ₂ _ hEq ↦ ?_)
      (fun y hy ↦ ?_)
      (fun _ _ ↦ rfl)
    · have hsupp : gridSupport (fun i : Fin n ↦ if hi : i ∈ I then (μ ⟨i, hi⟩).1 else 0) = I := by
        ext i
        rw [mem_gridSupport]
        by_cases hi : i ∈ I
        · simp [hi, (Finset.mem_filter.mp (μ ⟨i, hi⟩).2).2]
        · simp [hi]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsupp⟩
      rw [gridWeight_eq_card_gridSupport, hsupp, (Finset.mem_powersetCard.mp hI).2]
    · ext ⟨i, hi⟩
      have h := congrFun hEq i
      simp only [hi, ↓reduceDIte] at h
      exact h
    · rcases Finset.mem_filter.mp hy with ⟨_, hsupp⟩
      refine ⟨fun i ↦ ⟨y i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_gridSupport.mp (hsupp ▸ i.2)⟩⟩, Finset.mem_univ _, ?_⟩
      ext i
      by_cases hi : i ∈ I
      · simp [hi]
      · have hy0 : y i = 0 := by
          by_contra hne
          exact hi (hsupp ▸ mem_gridSupport.mpr hne)
        simp [hi, hy0]
  have hsphere_card : ((hammingSphere (s := s) (n := n) w).card : ℂ) =
      (PW.card : ℂ) * (((s : ℝ) - 1 : ℝ) : ℂ) ^ w := by
    have h1 := hfiber_sum (fun _ ↦ (1 : ℂ))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1]
    trans (∑ _I ∈ PW, (((s : ℝ) - 1 : ℝ) : ℂ) ^ w)
    · refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_coe, hSnz_card, (Finset.mem_powersetCard.mp hI).2, nsmul_eq_mul, mul_one]
      have hsub : ((s - 1 : ℕ) : ℂ) = (((s : ℝ) - 1 : ℝ) : ℂ) := by
        have hr : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
        exact_mod_cast hr
      rw [← hsub]
      push_cast
      rfl
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hsphere_char : ∀ α : Fin n → ZMod s,
      (1 / ((hammingSphere (s := s) (n := n) w).card : ℂ)) *
        ∑ y ∈ hammingSphere w, gridChar α y =
      ((1 / (PW.card : ℝ)) *
        ∑ I ∈ PW, (-1 / ((s : ℝ) - 1)) ^ ((gridSupport α ∩ I).card) : ℝ) := by
    intro α
    rw [hfiber_sum (gridChar α)]
    have hI_sum : ∀ I ∈ PW,
        ∑ μ : I → S_nz, gridChar α (fun i ↦ if hi : i ∈ I then (μ ⟨i, hi⟩).1 else 0) =
          ((((s : ℝ) - 1 : ℝ) : ℂ) ^ w) *
            (((-1 / ((s : ℝ) - 1) : ℝ) : ℂ) ^ ((gridSupport α ∩ I).card)) := by
      intro I hI
      have hIw : I.card = w := (Finset.mem_powersetCard.mp hI).2
      have hchar_I : ∀ μ : I → S_nz,
          gridChar α (fun i ↦ if hi : i ∈ I then (μ ⟨i, hi⟩).1 else 0) =
            ∏ j : I, ZMod.stdAddChar (α j.1 * (μ j).1) := by
        intro μ
        rw [gridChar_eq_prod]
        rw [← Finset.prod_subset (s₁ := I) (s₂ := Finset.univ) (Finset.subset_univ I)]
        · rw [← Finset.prod_attach I]
          refine Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
        · intro i _ hi_not
          simp [hi_not]
      simp_rw [hchar_I]
      rw [← Fintype.prod_sum (fun (j : I) (b : S_nz) ↦ ZMod.stdAddChar (α j.1 * b.1))]
      have h1d_nz : ∀ j : I,
          ∑ b : S_nz, ZMod.stdAddChar (α j.1 * b.1) =
            if α j.1 = 0 then (((s : ℝ) - 1 : ℝ) : ℂ) else -1 := by
        intro j
        have hsum_all := sum_stdAddChar_mul (α j.1)
        have hsplit : ∑ y : ZMod s, ZMod.stdAddChar (α j.1 * y) =
            1 + ∑ b : S_nz, ZMod.stdAddChar (α j.1 * b.1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod s))]
          simp only [mul_zero, AddChar.map_zero_eq_one]
          congr 1
          have herase : (Finset.univ : Finset (ZMod s)).erase 0 = S_nz := by
            ext b; simp [S_nz]
          rw [herase]
          exact (Finset.sum_coe_sort S_nz (fun b ↦ ZMod.stdAddChar (α j.1 * b))).symm
        rw [hsplit] at hsum_all
        by_cases hαj : α j.1 = 0
        · simp only [hαj, ↓reduceIte] at hsum_all ⊢
          push_cast
          linear_combination hsum_all
        · simp only [hαj, ↓reduceIte] at hsum_all ⊢
          linear_combination hsum_all
      simp_rw [h1d_nz]
      rw [Finset.prod_coe_sort I (fun i ↦ if α i = 0 then (((s : ℝ) - 1 : ℝ) : ℂ) else -1)]
      rw [← Finset.prod_filter_mul_prod_filter_not I (fun i ↦ α i ≠ 0)]
      have hfilt1 : I.filter (fun i ↦ α i ≠ 0) = gridSupport α ∩ I := by
        ext i; simp [mem_gridSupport, Finset.mem_inter, and_comm]
      have hcard_comp : (I.filter fun i ↦ ¬ α i ≠ 0).card + (gridSupport α ∩ I).card = w := by
        rw [← hfilt1, add_comm, Finset.card_filter_add_card_filter_not, hIw]
      have hp1 : (∏ i ∈ I.filter (fun i ↦ α i ≠ 0),
          if α i = 0 then (((s : ℝ) - 1 : ℝ) : ℂ) else -1) =
          (-1 : ℂ) ^ ((gridSupport α ∩ I).card) := by
        rw [hfilt1]
        trans (∏ _i ∈ gridSupport α ∩ I, (-1 : ℂ))
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : α i ≠ 0 := mem_gridSupport.mp (Finset.mem_inter.mp hi).1
          simp [hne]
        · simp
      have hp2 : (∏ i ∈ I.filter (fun i ↦ ¬ α i ≠ 0),
          if α i = 0 then (((s : ℝ) - 1 : ℝ) : ℂ) else -1) =
          ((((s : ℝ) - 1 : ℝ) : ℂ)) ^ (w - (gridSupport α ∩ I).card) := by
        trans (∏ _i ∈ I.filter (fun i ↦ ¬ α i ≠ 0), (((s : ℝ) - 1 : ℝ) : ℂ))
        · refine Finset.prod_congr rfl fun i hi ↦ by
            simp [not_not.mp (Finset.mem_filter.mp hi).2]
        · rw [Finset.prod_const]
          congr 1
          omega
      rw [hp1, hp2]
      have hs1_ne : ((((s : ℝ) - 1 : ℝ) : ℂ)) ≠ 0 := by
        have : (0 : ℝ) < (s : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          linarith
        exact_mod_cast this.ne'
      have hle_w : (gridSupport α ∩ I).card ≤ w := by omega
      have hpow_split : ((((s : ℝ) - 1 : ℝ) : ℂ)) ^ w =
          ((((s : ℝ) - 1 : ℝ) : ℂ)) ^ (w - (gridSupport α ∩ I).card) *
          ((((s : ℝ) - 1 : ℝ) : ℂ)) ^ ((gridSupport α ∩ I).card) := by
        rw [← pow_add, Nat.sub_add_cancel hle_w]
      rw [hpow_split]
      push_cast
      rw [div_pow, mul_assoc]
      have hcancel : ((s : ℂ) - 1) ^ (gridSupport α ∩ I).card *
          ((-1 : ℂ) ^ (gridSupport α ∩ I).card / ((s : ℂ) - 1) ^ (gridSupport α ∩ I).card) =
          (-1 : ℂ) ^ (gridSupport α ∩ I).card := by
        have hne_p : ((s : ℂ) - 1) ^ (gridSupport α ∩ I).card ≠ 0 :=
          pow_ne_zero _ (by simpa using hs1_ne)
        field_simp
      rw [hcancel, mul_comm]
    rw [Finset.sum_congr rfl hI_sum, ← Finset.mul_sum, hsphere_card]
    have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := by
      have hI₀ : Finset.image (Fin.castLE hw) Finset.univ ∈ PW := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]
      exact_mod_cast Finset.card_pos.mpr ⟨_, hI₀⟩
    have hPW_ne : (PW.card : ℂ) ≠ 0 := by exact_mod_cast hPW_pos.ne'
    have hs1_ne : ((((s : ℝ) - 1 : ℝ) : ℂ)) ^ w ≠ 0 := by
      apply pow_ne_zero
      have : (0 : ℝ) < (s : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        linarith
      exact_mod_cast this.ne'
    push_cast
    push_cast at hs1_ne
    field_simp
  apply Complex.ofReal_injective
  unfold sphericalSetCorr
  simp_rw [hind]
  have hswap : ((1 / ((s : ℝ) ^ n)) * (1 / ((hammingSphere (s := s) (n := n) w).card : ℝ)) *
      ∑ x : Fin n → ZMod s, ∑ y ∈ hammingSphere w, f x * f (x + y)) =
      (1 / ((hammingSphere (s := s) (n := n) w).card : ℝ)) *
        ∑ y ∈ hammingSphere w, ((1 / ((s : ℝ) ^ n)) * ∑ x : Fin n → ZMod s, f x * f (x + y)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hswap, Complex.ofReal_mul, Complex.ofReal_sum]
  conv_lhs =>
    arg 2; arg 2; ext y
    rw [expect_mul_shift_eq_sum_fourierCoeff_sq f y]
  push_cast
  have hlhs_dist : ((1 / ((hammingSphere (s := s) (n := n) w).card : ℂ)) *
      ∑ y ∈ hammingSphere w, ∑ α : Fin n → ZMod s,
        (‖gridFourierCoeff fc α‖ : ℂ) ^ 2 * gridChar α y) =
      ∑ α : Fin n → ZMod s, ∑ y ∈ hammingSphere w,
        (1 / ((hammingSphere (s := s) (n := n) w).card : ℂ)) *
          ((‖gridFourierCoeff fc α‖ : ℂ) ^ 2 * gridChar α y) := by
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext y; rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlhs_dist]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hpull : (∑ y ∈ hammingSphere w,
      (1 / ((hammingSphere (s := s) (n := n) w).card : ℂ)) *
        ((‖gridFourierCoeff fc α‖ : ℂ) ^ 2 * gridChar α y)) =
      (‖gridFourierCoeff fc α‖ : ℂ) ^ 2 *
        ((1 / ((hammingSphere (s := s) (n := n) w).card : ℂ)) *
          ∑ y ∈ hammingSphere w, gridChar α y) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hpull, hsphere_char α]
  push_cast
  rfl

private lemma spherical_bernoulli_threshold {s : ℕ} (hs : 2 ≤ s) :
    let L : ℝ := Real.logb 2 (s : ℝ)
    let ε : ℝ := 1 / (4096 * L)
    let q : ℝ := 2 + ε
    let ρ_tilde : ℝ := (2 : ℝ) ^ (-(1 / 2048 : ℝ))
    ρ_tilde ≤ (1 / (q - 1)) * (1 / (s : ℝ)) ^ (1 - 2 / q) ∧
      1 + 1 / (16384 * L) ≤ 2 - 2 / q := by
  intro L ε q ρ_tilde
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hs_real
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 4096 := by
    dsimp [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq_ge2 : 2 < q := by dsimp [q]; linarith
  constructor
  · have hexp1_le_2_32 : Real.exp 1 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
      have h16 : (15 : ℝ) / 16 ≤ Real.exp (-(1 / 16 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
      have h16_inv : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
        rw [Real.exp_neg] at h16
        have hexp_pos := Real.exp_pos (1 / 16 : ℝ)
        have := (le_inv_comm₀ (by norm_num) hexp_pos).mp h16
        norm_num at this
        exact this
      have hexp1_pow : Real.exp 1 ≤ (16 / 15 : ℝ) ^ (16 : ℕ) := by
        have h16_mul : Real.exp 1 = (Real.exp (1 / 16 : ℝ)) ^ (16 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h16_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h16_inv 16
      have hnum : ((16 / 15 : ℝ) ^ (16 : ℕ)) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
        have hr : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 8 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hr, ← pow_mul]
        norm_num
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity)
        (by simpa [sq] using (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_pow 2).trans hnum)
    have h1_add_ε : 1 + ε ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) := by
      calc 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
        _ = (Real.exp 1) ^ ε := by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
        _ ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ ε :=
            Real.rpow_le_rpow (Real.exp_pos 1).le hexp1_le_2_32 hε_pos.le
        _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * ε) := by rw [← Real.rpow_mul (by norm_num)]
    have hinv_q : (2 : ℝ) ^ (-((3 / 2 : ℝ) * ε)) ≤ 1 / (q - 1) := by
      have hq1 : q - 1 = 1 + ε := by dsimp [q]; ring
      rw [hq1, Real.rpow_neg (by norm_num), inv_eq_one_div]
      exact one_div_le_one_div_of_le (by linarith) h1_add_ε
    have hs_eq_2L : (s : ℝ) = (2 : ℝ) ^ L :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    have h1s_pow : (1 / (s : ℝ)) ^ (1 - 2 / q) = (2 : ℝ) ^ (-(L * (1 - 2 / q))) := by
      rw [one_div, hs_eq_2L, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [h1s_pow]
    have hL_term : L * (1 - 2 / q) ≤ 1 / 8192 := by
      have hrew : L * (1 - 2 / q) = (L * ε) / q := by
        dsimp [q]
        have hq_ne : 2 + ε ≠ 0 := by linarith
        field_simp
        ring
      have hLε : L * ε = 1 / 4096 := by
        dsimp [ε]
        have hL_ne : L ≠ 0 := by linarith
        field_simp
      rw [hrew, hLε]
      have : (1 / 4096 : ℝ) / q ≤ (1 / 4096 : ℝ) / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_ge2.le
      linarith
    calc ρ_tilde = (2 : ℝ) ^ (-(1 / 2048 : ℝ)) := rfl
      _ ≤ (2 : ℝ) ^ (-((3 / 2 : ℝ) * ε) + -(L * (1 - 2 / q))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-((3 / 2 : ℝ) * ε)) * (2 : ℝ) ^ (-(L * (1 - 2 / q))) :=
          Real.rpow_add (by norm_num) _ _
      _ ≤ (1 / (q - 1)) * (2 : ℝ) ^ (-(L * (1 - 2 / q))) :=
          mul_le_mul_of_nonneg_right hinv_q (by positivity)
  · have hrew : 2 - 2 / q = 1 + ε / q := by
      dsimp [q]
      have hq_ne : 2 + ε ≠ 0 := by linarith
      field_simp
      ring
    rw [hrew]
    have hq_le4 : q ≤ 4 := by dsimp [q]; linarith
    have hdiv : ε / 4 ≤ ε / q := div_le_div_of_nonneg_left hε_pos.le (by linarith) hq_le4
    have hε4 : ε / 4 = 1 / (16384 * L) := by dsimp [ε]; ring
    linarith

/-- **Spherical small-set expansion over `Fin n → ZMod s` for `s ≥ 3`** (Amireddy–Srinivasan–Sudan
Theorem 6.4): for `s ≥ 3`, `1 ≤ w ≤ n` with `1 / 32 ≤ (w : ℝ) / n`, and any subset
`A : Finset (Fin n → ZMod s)` of density `δ = A.card / s^n`,
`sphericalSetCorr w A ≤ 2 * δ ^ (1 + 1 / (2 ^ 14 * Real.logb 2 s))`. -/
theorem spherical_small_set_expansion_ge_three {s n w : ℕ} [NeZero s] (hs : 3 ≤ s)
    (hw_pos : 1 ≤ w) (hw_le : w ≤ n) (hν : (1 / 32 : ℝ) ≤ (w : ℝ) / n)
    (A : Finset (Fin n → ZMod s)) :
    let δ : ℝ := (A.card : ℝ) / ((s : ℝ) ^ n)
    let lam : ℝ := 1 / (16384 * Real.logb 2 (s : ℝ))
    sphericalSetCorr w A ≤ 2 * δ ^ (1 + lam) := by
  classical
  intro δ lam
  have hn_pos : 1 ≤ n := hw_pos.trans hw_le
  let PW := (Finset.univ : Finset (Fin n)).powersetCard w
  let ρ_tilde : ℝ := (2 : ℝ) ^ (-(1 / 2048 : ℝ))
  have hρ_tilde_pos : 0 < ρ_tilde := Real.rpow_pos_of_pos (by norm_num) _
  have heig_le : ∀ α : Fin n → ZMod s,
      (1 / (PW.card : ℝ)) * ∑ I ∈ PW, (-1 / ((s : ℝ) - 1)) ^ ((gridSupport α ∩ I).card) ≤
        2 * ρ_tilde ^ gridWeight α := by
    intro α
    let J := gridSupport α
    let k := J.card
    let ν : ℝ := (w : ℝ) / n
    have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := powersetCard_univ_card_pos hw_le
    have hpt : ∀ m : ℕ, (-1 / ((s : ℝ) - 1)) ^ m ≤ ((1 / 2 : ℝ)) ^ m := by
      intro m
      have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have h_abs : |-1 / ((s : ℝ) - 1)| ≤ 1 / 2 := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      calc (-1 / ((s : ℝ) - 1)) ^ m
        _ ≤ |(-1 / ((s : ℝ) - 1)) ^ m| := le_abs_self _
        _ = |-1 / ((s : ℝ) - 1)| ^ m := abs_pow _ m
        _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (abs_nonneg _) h_abs m
    calc (1 / (PW.card : ℝ)) * ∑ I ∈ PW, (-1 / ((s : ℝ) - 1)) ^ ((J ∩ I).card)
      _ ≤ (1 / (PW.card : ℝ)) * ∑ I ∈ PW, ((1 / 2 : ℝ)) ^ ((J ∩ I).card) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ ↦ hpt _) (by positivity)
      _ ≤ ((PW.filter fun I ↦ ((J ∩ I).card : ℝ) < ν * (k : ℝ) / 2).card : ℝ) / (PW.card : ℝ) +
            (2 : ℝ) ^ (-(ν * (k : ℝ) / 2)) := by
          rw [← Finset.sum_filter_add_sum_filter_not PW
            (fun I ↦ ((J ∩ I).card : ℝ) < ν * (k : ℝ) / 2), mul_add]
          refine add_le_add ?_ ?_
          · have h1 : ∑ I ∈ PW.filter (fun I ↦ ((J ∩ I).card : ℝ) < ν * (k : ℝ) / 2),
                ((1 / 2 : ℝ)) ^ ((J ∩ I).card) ≤
                ∑ _I ∈ PW.filter (fun I ↦ ((J ∩ I).card : ℝ) < ν * (k : ℝ) / 2), (1 : ℝ) :=
              Finset.sum_le_sum fun I _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
            calc (1 / (PW.card : ℝ)) * ∑ I ∈ PW.filter _, ((1 / 2 : ℝ)) ^ ((J ∩ I).card)
              _ ≤ (1 / (PW.card : ℝ)) * ∑ _I ∈ PW.filter _, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = ((PW.filter _).card : ℝ) / (PW.card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
          · have h2 : ∑ I ∈ PW.filter (fun I ↦ ¬ ((J ∩ I).card : ℝ) < ν * (k : ℝ) / 2),
                ((1 / 2 : ℝ)) ^ ((J ∩ I).card) ≤
                ∑ _I ∈ PW, (2 : ℝ) ^ (-(ν * (k : ℝ) / 2)) := by
              calc ∑ I ∈ PW.filter (fun I ↦ ¬ ((J ∩ I).card : ℝ) < ν * (k : ℝ) / 2),
                    ((1 / 2 : ℝ)) ^ ((J ∩ I).card)
                _ ≤ ∑ _I ∈ PW.filter (fun I ↦ ¬ ((J ∩ I).card : ℝ) < ν * (k : ℝ) / 2),
                      (2 : ℝ) ^ (-(ν * (k : ℝ) / 2)) := by
                    refine Finset.sum_le_sum fun I hI ↦ ?_
                    have hge : ν * (k : ℝ) / 2 ≤ ((J ∩ I).card : ℝ) :=
                      not_lt.mp (Finset.mem_filter.mp hI).2
                    have hpow2 : ((1 / 2 : ℝ)) ^ ((J ∩ I).card) =
                        (2 : ℝ) ^ (-(((J ∩ I).card : ℝ))) := by
                      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
                    rw [hpow2]
                    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ ≤ ∑ _I ∈ PW, (2 : ℝ) ^ (-(ν * (k : ℝ) / 2)) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun _ _ _ ↦ by positivity)
            calc (1 / (PW.card : ℝ)) * ∑ I ∈ PW.filter _, ((1 / 2 : ℝ)) ^ ((J ∩ I).card)
              _ ≤ (1 / (PW.card : ℝ)) * ∑ _I ∈ PW, (2 : ℝ) ^ (-(ν * (k : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = (2 : ℝ) ^ (-(ν * (k : ℝ) / 2)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ ≤ 2 * ρ_tilde ^ k := by
          have htail := card_powersetCard_inter_lt_half_mean_le_exp hw_le J
          have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hexp_le_2pow : Real.exp (-(ν ^ 2 * (k : ℝ)) / 2) ≤ ρ_tilde ^ k := by
            have hν_sq : (1 / 1024 : ℝ) ≤ ν ^ 2 := by
              have : (1 / 32 : ℝ) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (by norm_num) hν 2
              norm_num at this
              exact this
            have h1 : Real.exp (-(ν ^ 2 * (k : ℝ)) / 2) ≤ Real.exp (-((k : ℝ) / 2048)) :=
              Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
            have h2 : (2 : ℝ) ^ (-((k : ℝ) / 2048)) = ρ_tilde ^ k := by
              dsimp [ρ_tilde]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
            refine h1.trans ?_
            rw [← h2, Real.exp_neg, Real.rpow_neg (by norm_num)]
            refine inv_anti₀ (by positivity) ?_
            calc (2 : ℝ) ^ ((k : ℝ) / 2048)
              _ ≤ (Real.exp 1) ^ ((k : ℝ) / 2048) :=
                  Real.rpow_le_rpow (by norm_num) h2_le_exp1 (by positivity)
              _ = Real.exp ((k : ℝ) / 2048) := by
                  rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
          have h2pow_le : (2 : ℝ) ^ (-(ν * (k : ℝ) / 2)) ≤ ρ_tilde ^ k := by
            have h2 : (2 : ℝ) ^ (-((k : ℝ) / 2048)) = ρ_tilde ^ k := by
              dsimp [ρ_tilde]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
            rw [← h2]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have : (k : ℝ) / 64 ≤ ν * (k : ℝ) / 2 := by nlinarith
            linarith
          linarith
      _ = 2 * ρ_tilde ^ gridWeight α := by
          dsimp [k, J]
          rw [gridWeight_eq_card_gridSupport]
  rw [sphericalSetCorr_eq_sum_fourierCoeff (by omega) hw_le A]
  let L : ℝ := Real.logb 2 (s : ℝ)
  let ε : ℝ := 1 / (4096 * L)
  let q : ℝ := 2 + ε
  obtain ⟨hρ_thresh, hexp_thresh⟩ := spherical_bernoulli_threshold (s := s) (by omega)
  have hq_ge2 : 2 ≤ q := by
    have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
    have hL_ge1 : 1 ≤ L := by
      dsimp [L]
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hs_real
    have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
    dsimp [q]; linarith
  have hbern := bernoulli_small_set_expansion (s := s) (n := n) (by omega) hq_ge2
    hρ_tilde_pos.le hρ_thresh A
  rw [bernoulliNoiseCorr_eq_sum_fourierCoeff] at hbern
  have hfc_eq : (fun x : Fin n → ZMod s ↦ ((if x ∈ A then (1 : ℝ) else 0 : ℝ) : ℂ)) =
      (fun x ↦ if x ∈ A then (1 : ℂ) else 0) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [hfc_eq] at hbern
  calc ∑ α : Fin n → ZMod s,
        ‖gridFourierCoeff (fun x ↦ if x ∈ A then (1 : ℂ) else 0) α‖ ^ 2 *
          ((1 / (PW.card : ℝ)) * ∑ I ∈ PW, (-1 / ((s : ℝ) - 1)) ^ ((gridSupport α ∩ I).card))
    _ ≤ ∑ α : Fin n → ZMod s,
          ‖gridFourierCoeff (fun x ↦ if x ∈ A then (1 : ℂ) else 0) α‖ ^ 2 *
            (2 * ρ_tilde ^ gridWeight α) := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (heig_le α) (sq_nonneg _)
    _ = 2 * ∑ α : Fin n → ZMod s,
          ‖gridFourierCoeff (fun x ↦ if x ∈ A then (1 : ℂ) else 0) α‖ ^ 2 *
            ρ_tilde ^ gridWeight α := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
    _ ≤ 2 * δ ^ (2 - 2 / q) := mul_le_mul_of_nonneg_left hbern (by norm_num)
    _ ≤ 2 * δ ^ (1 + lam) := by
        by_cases hA : A = ∅
        · subst hA
          have h2 : (0 : ℝ) < 1 + lam := by
            have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
            have hL_ge1 : 1 ≤ L := by
              dsimp [L]
              rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
              exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hs_real
            dsimp [lam]; positivity
          have h1 : 0 < 2 - 2 / q := lt_of_lt_of_le h2 hexp_thresh
          dsimp [δ]
          simp [Real.zero_rpow h1.ne', Real.zero_rpow h2.ne']
        · have hδ_pos : 0 < δ := by
            obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
            have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x₀, hx₀⟩
            dsimp [δ]; positivity
          have hδ_le1 : δ ≤ 1 := by
            dsimp [δ]
            refine (div_le_one (by positivity)).mpr ?_
            have hle : A.card ≤ Fintype.card (Fin n → ZMod s) := Finset.card_le_univ A
            rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
            exact_mod_cast hle
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hexp_thresh) (by norm_num)

private lemma card_unsplit_powersetCard_le {n w t : ℕ} (hn128 : 128 ≤ n)
    (hw_lo : (1 / 32 : ℝ) ≤ (w : ℝ) / n) (hw_hi : (w : ℝ) / n ≤ 31 / 32)
    (ht : t ≤ n / 128)
    (u v : Fin t → Fin n)
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (huv_disj : ∀ r₁ r₂ : Fin t, u r₁ ≠ v r₂) :
    let PW := (Finset.univ : Finset (Fin n)).powersetCard w
    (((PW.filter fun I ↦ ∀ r : Fin t, (u r ∈ I ↔ v r ∈ I)).card : ℝ) / (PW.card : ℝ)) ≤
      ((2047 / 2048 : ℝ)) ^ t := by
  intro PW
  have hw_le : w ≤ n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have := (div_le_iff₀ hn_pos).mp (hw_hi.trans (by norm_num : (31 / 32 : ℝ) ≤ 1))
    exact_mod_cast (show (w : ℝ) ≤ (n : ℝ) by linarith)
  have h32w : n ≤ 32 * w := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h := (le_div_iff₀ hn_pos).mp hw_lo
    have h' : (n : ℝ) ≤ 32 * (w : ℝ) := by linarith
    exact_mod_cast h'
  have h32nw : n ≤ 32 * (n - w) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h := (div_le_iff₀ hn_pos).mp hw_hi
    have h' : (n : ℝ) ≤ 32 * ((n : ℝ) - (w : ℝ)) := by linarith
    rw [← Nat.cast_sub hw_le] at h'
    exact_mod_cast h'
  let P (j : ℕ) : Finset (Finset (Fin n)) :=
    PW.filter fun I ↦ ∀ r : Fin t, r.1 < j → (u r ∈ I ↔ v r ∈ I)
  have hstep : ∀ j : ℕ, j < t → 2048 * (P (j + 1)).card ≤ 2047 * (P j).card := by
    intro j hj
    let r_j : Fin t := ⟨j, hj⟩
    let pref : Finset (Fin t) := Finset.univ.filter fun r : Fin t ↦ r.1 < j
    have hpref_card : pref.card = j := by
      have heq : pref = Finset.image (fun i : Fin j ↦ (⟨i.1, lt_trans i.2 hj⟩ : Fin t))
          Finset.univ := by
        ext r
        simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨⟨r.1, h⟩, by ext; rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
      have hinj_pref : Function.Injective (fun i : Fin j ↦ (⟨i.1, lt_trans i.2 hj⟩ : Fin t)) :=
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
      rw [heq, Finset.card_image_of_injective _ hinj_pref, Finset.card_fin]
    let used : Finset (Fin n) := pref.image u ∪ pref.image v
    have hused_card : used.card ≤ 2 * j := by
      calc used.card ≤ (pref.image u).card + (pref.image v).card := Finset.card_union_le _ _
        _ ≤ pref.card + pref.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * j := by rw [hpref_card]; ring
    let R : Finset (Fin n) := Finset.univ \ used
    have hu_in_R : u r_j ∈ R := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [used, Finset.mem_union, Finset.mem_image, pref, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro (⟨r, hr, hur⟩ | ⟨r, _, hvr⟩)
      · have := hu_inj hur; subst this; exact Nat.lt_irrefl j hr
      · exact huv_disj r_j r hvr.symm
    have hv_in_R : v r_j ∈ R := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [used, Finset.mem_union, Finset.mem_image, pref, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro (⟨r, _, hur⟩ | ⟨r, hr, hvr⟩)
      · exact huv_disj r r_j hur
      · have := hv_inj hvr; subst this; exact Nat.lt_irrefl j hr
    have huv_ne : u r_j ≠ v r_j := huv_disj r_j r_j
    have hP_succ : P (j + 1) = (P j).filter (fun I ↦ u r_j ∈ I ↔ v r_j ∈ I) := by
      ext I
      simp only [P, Finset.mem_filter]
      constructor
      · rintro ⟨hPW, hall⟩
        refine ⟨⟨hPW, fun r hr ↦ hall r (Nat.lt_succ_of_lt hr)⟩, hall r_j (Nat.lt_succ_self j)⟩
      · rintro ⟨⟨hPW, hall⟩, hcur⟩
        refine ⟨hPW, fun r hr ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact hall r hlt
        · have hrr : r = r_j := Fin.ext heq
          subst hrr; exact hcur
    let S_split_j := (P j).filter fun I ↦ ¬ (u r_j ∈ I ↔ v r_j ∈ I)
    have hP_part : (P j).card = (P (j + 1)).card + S_split_j.card := by
      rw [hP_succ]
      exact (Finset.card_filter_add_card_filter_not (s := P j)
        (p := fun I ↦ u r_j ∈ I ↔ v r_j ∈ I)).symm
    have hpair_eq : ∀ x ∈ R, ∀ y ∈ R.erase x,
        ((P j).filter fun I ↦ ¬ (x ∈ I ↔ y ∈ I)).card = S_split_j.card := by
      intro x hx y hy
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyR : y ∈ R := (Finset.mem_erase.mp hy).2
      let σ₁ := Equiv.swap (u r_j) x
      let v' := σ₁ (v r_j)
      have hv'_R : v' ∈ R := by
        dsimp [v', σ₁]
        by_cases hvx : v r_j = x
        · rw [hvx, Equiv.swap_apply_right]; exact hu_in_R
        · rw [Equiv.swap_apply_of_ne_of_ne huv_ne.symm hvx]; exact hv_in_R
      have hv'_ne_x : v' ≠ x := by
        intro hEq
        have : σ₁ (v r_j) = σ₁ (u r_j) := hEq.trans (Equiv.swap_apply_left (u r_j) x).symm
        exact huv_ne (σ₁.injective this).symm
      let σ₂ := Equiv.swap v' y
      let σ : Equiv.Perm (Fin n) := σ₂ * σ₁
      have hσ_u : σ (u r_j) = x := by
        dsimp [σ, σ₁, σ₂]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv'_ne_x.symm hxy.symm]
      have hσ_v : σ (v r_j) = y := by
        dsimp [σ, σ₁, σ₂, v']
        rw [Equiv.swap_apply_left]
      have hσ_fix : ∀ z ∈ used, σ z = z := by
        intro z hz
        have hz_not_R : z ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 hz
        have h1 : z ≠ u r_j := fun h ↦ hz_not_R (h ▸ hu_in_R)
        have h2 : z ≠ x := fun h ↦ hz_not_R (h ▸ hx)
        have h3 : z ≠ v' := fun h ↦ hz_not_R (h ▸ hv'_R)
        have h4 : z ≠ y := fun h ↦ hz_not_R (h ▸ hyR)
        dsimp [σ, σ₁, σ₂]
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      have hmem_σ : ∀ (S : Finset (Fin n)) (z : Fin n), σ z ∈ Finset.image σ S ↔ z ∈ S :=
        fun S z ↦ by simp [Finset.mem_image, σ.injective.eq_iff]
      have hmem_symm : ∀ (S : Finset (Fin n)) (z : Fin n),
          z ∈ Finset.image σ.symm S ↔ σ z ∈ S := by
        intro S z
        simp only [Finset.mem_image]
        exact ⟨fun ⟨w', hw', hEq⟩ ↦ by subst hEq; simpa using hw',
          fun hz ↦ ⟨σ z, hz, σ.symm_apply_apply z⟩⟩
      symm
      refine Finset.card_bij (fun I _ ↦ Finset.image σ I)
        (fun I hI ↦ ?_)
        (fun I₁ _ I₂ _ hEq ↦ ?_)
        (fun J hJ ↦ ?_)
      · rcases Finset.mem_filter.mp hI with ⟨hPj, hsp⟩
        rcases Finset.mem_filter.mp hPj with ⟨hPW, hall⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_image_of_injective _ σ.injective, (Finset.mem_powersetCard.mp hPW).2]
        · intro r hr
          have hur_used : u r ∈ used := Finset.mem_union_left _
            (Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
          have hvr_used : v r ∈ used := Finset.mem_union_right _
            (Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
          rw [← hσ_fix (u r) hur_used, ← hσ_fix (v r) hvr_used, hmem_σ, hmem_σ]
          exact hall r hr
        · rw [← hσ_u, ← hσ_v, hmem_σ, hmem_σ]
          exact hsp
      · have h1 := congrArg (Finset.image σ.symm) hEq
        simpa [Finset.image_image] using h1
      · rcases Finset.mem_filter.mp hJ with ⟨hPj, hsp⟩
        rcases Finset.mem_filter.mp hPj with ⟨hPW, hall⟩
        refine ⟨Finset.image σ.symm J,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_image_of_injective _ σ.symm.injective,
            (Finset.mem_powersetCard.mp hPW).2]
        · intro r hr
          have hur_used : u r ∈ used := Finset.mem_union_left _
            (Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
          have hvr_used : v r ∈ used := Finset.mem_union_right _
            (Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
          rw [hmem_symm, hmem_symm, hσ_fix (u r) hur_used, hσ_fix (v r) hvr_used]
          exact hall r hr
        · rw [hmem_symm, hmem_symm, hσ_u, hσ_v]
          exact hsp
        · ext z; simp [Finset.mem_image]
    have hR_card_ge : 2 ≤ R.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
      dsimp [R]
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have hdiv128 : 2 * (n / 128) ≤ n := by omega
      have : 2 * j < 2 * (n / 128) := by omega
      omega
    have hR_le_n : R.card ≤ n := by
      simpa using Finset.card_le_univ R
    have hdouble_lhs :
        ∑ x ∈ R, ∑ y ∈ R.erase x, ((P j).filter fun I ↦ ¬ (x ∈ I ↔ y ∈ I)).card =
          R.card * (R.card - 1) * S_split_j.card := by
      trans (∑ x ∈ R, ∑ _y ∈ R.erase x, S_split_j.card)
      · refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hpair_eq x hx y hy
      · simp_rw [Finset.sum_const, smul_eq_mul]
        trans (∑ _x ∈ R, (R.card - 1) * S_split_j.card)
        · refine Finset.sum_congr rfl fun x hx ↦ by rw [Finset.card_erase_of_mem hx]
        · rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    have hdouble_rhs :
        ∑ x ∈ R, ∑ y ∈ R.erase x, ((P j).filter fun I ↦ ¬ (x ∈ I ↔ y ∈ I)).card =
          ∑ I ∈ P j, 2 * (I ∩ R).card * (R \ I).card := by
      have hlhs_ones : (∑ x ∈ R, ∑ y ∈ R.erase x,
          ((P j).filter fun I ↦ ¬ (x ∈ I ↔ y ∈ I)).card) =
          ∑ x ∈ R, ∑ y ∈ R.erase x, ∑ I ∈ P j, if ¬ (x ∈ I ↔ y ∈ I) then 1 else 0 := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hlhs_ones]
      trans (∑ I ∈ P j, ∑ x ∈ R, ∑ y ∈ R.erase x, if ¬ (x ∈ I ↔ y ∈ I) then 1 else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      · refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← Finset.sum_filter_add_sum_filter_not R (fun x ↦ x ∈ I)]
        have hf1 : R.filter (fun x ↦ x ∈ I) = I ∩ R := by
          ext x; simp [Finset.mem_inter, and_comm]
        have hf2 : R.filter (fun x ↦ ¬ x ∈ I) = R \ I := by
          ext x; simp [Finset.mem_sdiff]
        rw [hf1, hf2]
        have hs1 : ∑ x ∈ I ∩ R, (∑ y ∈ R.erase x, if ¬ (x ∈ I ↔ y ∈ I) then 1 else 0) =
            (I ∩ R).card * (R \ I).card := by
          trans (∑ _x ∈ I ∩ R, (R \ I).card)
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxI : x ∈ I := (Finset.mem_inter.mp hx).1
            simp only [hxI, true_iff]
            rw [← Finset.card_filter]
            congr 1; ext y
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
            exact ⟨fun ⟨⟨_, hyR⟩, hyI⟩ ↦ ⟨hyR, hyI⟩,
              fun ⟨hyR, hyI⟩ ↦ ⟨⟨fun h ↦ hyI (h ▸ hxI), hyR⟩, hyI⟩⟩
          · rw [Finset.sum_const, smul_eq_mul]
        have hs2 : ∑ x ∈ R \ I, (∑ y ∈ R.erase x, if ¬ (x ∈ I ↔ y ∈ I) then 1 else 0) =
            (R \ I).card * (I ∩ R).card := by
          trans (∑ _x ∈ R \ I, (I ∩ R).card)
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
            simp only [hxI, false_iff, not_not]
            rw [← Finset.card_filter]
            congr 1; ext y
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
            exact ⟨fun ⟨⟨_, hyR⟩, hyI⟩ ↦ ⟨hyI, hyR⟩,
              fun ⟨hyI, hyR⟩ ↦ ⟨⟨fun h ↦ hxI (h ▸ hyI), hyR⟩, hyI⟩⟩
          · rw [Finset.sum_const, smul_eq_mul]
        rw [hs1, hs2]
        ring
    have hI_lower : ∀ I ∈ P j,
        R.card * (R.card - 1) ≤ 2048 * (2 * (I ∩ R).card * (R \ I).card) := by
      intro I hI
      have hIw : I.card = w := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      have hIR_ge : w - 2 * j ≤ (I ∩ R).card := by
        have hsub : I \ used ⊆ I ∩ R := fun z hz ↦
          Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩⟩
        have hc := Finset.card_le_card hsub
        have hsd := Finset.card_le_card_sdiff_add_card (s := I) (t := used)
        rw [hIw] at hsd
        omega
      have hRI_ge : (n - w) - 2 * j ≤ (R \ I).card := by
        have hsub : (Finset.univ \ I) \ used ⊆ R \ I := fun z hz ↦ by
          rcases Finset.mem_sdiff.mp hz with ⟨hzI, hz_used⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_used⟩,
            (Finset.mem_sdiff.mp hzI).2⟩
        have hc := Finset.card_le_card hsub
        have hsd := Finset.card_le_card_sdiff_add_card (s := Finset.univ \ I) (t := used)
        have hcomp : (Finset.univ \ I).card = n - w := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
            Fintype.card_fin, hIw]
        rw [hcomp] at hsd
        omega
      have h64_1 : R.card ≤ 64 * (I ∩ R).card := by omega
      have h64_2 : R.card ≤ 64 * (R \ I).card := by omega
      calc R.card * (R.card - 1)
        _ ≤ R.card * R.card := Nat.mul_le_mul_left R.card (Nat.sub_le _ _)
        _ ≤ (64 * (I ∩ R).card) * (64 * (R \ I).card) := Nat.mul_le_mul h64_1 h64_2
        _ = 2048 * (2 * (I ∩ R).card * (R \ I).card) := by ring
    have hmul_sum :
        R.card * (R.card - 1) * (P j).card ≤
          2048 * (R.card * (R.card - 1) * S_split_j.card) := by
      rw [← hdouble_lhs, hdouble_rhs, Finset.mul_sum]
      trans (∑ _I ∈ P j, R.card * (R.card - 1))
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · exact Finset.sum_le_sum hI_lower
    have hR_prod_pos : 0 < R.card * (R.card - 1) :=
      Nat.mul_pos (by omega) (by omega)
    have hcancel : (P j).card ≤ 2048 * S_split_j.card := by
      have hrew : 2048 * (R.card * (R.card - 1) * S_split_j.card) =
          R.card * (R.card - 1) * (2048 * S_split_j.card) := by ring
      rw [hrew] at hmul_sum
      exact Nat.le_of_mul_le_mul_left hmul_sum hR_prod_pos
    omega
  have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := powersetCard_univ_card_pos hw_le
  have hind : ∀ j : ℕ, j ≤ t → ((P j).card : ℝ) ≤ ((2047 / 2048 : ℝ)) ^ j * (PW.card : ℝ) := by
    intro j
    induction j with
    | zero =>
        intro _
        have hP0 : P 0 = PW := by
          ext I; simp [P]
        rw [hP0, pow_zero, one_mul]
    | succ j ih =>
        intro hj
        have hst : (2048 : ℝ) * ((P (j + 1)).card : ℝ) ≤ (2047 : ℝ) * ((P j).card : ℝ) := by
          exact_mod_cast hstep j (Nat.lt_of_succ_le hj)
        calc ((P (j + 1)).card : ℝ)
          _ ≤ (2047 / 2048 : ℝ) * ((P j).card : ℝ) := by linarith
          _ ≤ (2047 / 2048 : ℝ) * (((2047 / 2048 : ℝ)) ^ j * (PW.card : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (by norm_num)
          _ = ((2047 / 2048 : ℝ)) ^ (j + 1) * (PW.card : ℝ) := by rw [pow_succ']; ring
  have hPt : P t = PW.filter (fun I ↦ ∀ r : Fin t, u r ∈ I ↔ v r ∈ I) := by
    ext I
    simp only [P, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun r ↦ h2 r r.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun r _ ↦ h2 r⟩⟩
  rw [← hPt, div_le_iff₀ hPW_pos]
  exact hind t le_rfl

private lemma boolean_spherical_eigenvalue_abs_le {n w : ℕ} (hn_small : 128 ≤ n)
    (hw_lo : (1 / 32 : ℝ) ≤ (w : ℝ) / n) (hw_hi : (w : ℝ) / n ≤ 31 / 32)
    (hw_le : w ≤ n) (α : Fin n → ZMod 2) :
    let PW := (Finset.univ : Finset (Fin n)).powersetCard w
    let ρ₂ : ℝ := Real.exp (-(1 / 262144 : ℝ))
    |(1 / (PW.card : ℝ)) *
      ∑ I ∈ PW, (-1 / ((2 : ℝ) - 1)) ^ ((gridSupport α ∩ I).card)| ≤
      ρ₂ ^ (min (gridWeight α) (n - gridWeight α)) := by
  classical
  intro PW ρ₂
  have hneg1 : (-1 / ((2 : ℝ) - 1)) = -1 := by norm_num
  rw [hneg1]
  let J := gridSupport α
  let k := J.card
  let m := min k (n - k)
  let t := min m (n / 128)
  have ht_le_k : t ≤ k := (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
  have ht_le_nk : t ≤ n - k := (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
  have ht_le_128 : t ≤ n / 128 := Nat.min_le_right _ _
  have hJc_card : Jᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨U, hUJ, hU_card⟩ := Finset.exists_subset_card_eq ht_le_k
  obtain ⟨V, hVJc, hV_card⟩ := Finset.exists_subset_card_eq (ht_le_nk.trans_eq hJc_card.symm)
  let eu : Fin t ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
  let ev : Fin t ≃ V := (Fintype.equivFinOfCardEq (by simp [hV_card])).symm
  let u : Fin t → Fin n := fun r ↦ (eu r).1
  let v : Fin t → Fin n := fun r ↦ (ev r).1
  have hu_in_J : ∀ r : Fin t, u r ∈ J := fun r ↦ hUJ (eu r).2
  have hv_not_J : ∀ r : Fin t, v r ∉ J :=
    fun r ↦ Finset.mem_compl.mp (hVJc (ev r).2)
  have hu_inj : Function.Injective u := fun r₁ r₂ h ↦ eu.injective (Subtype.ext h)
  have hv_inj : Function.Injective v := fun r₁ r₂ h ↦ ev.injective (Subtype.ext h)
  have huv_disj : ∀ r₁ r₂ : Fin t, u r₁ ≠ v r₂ :=
    fun r₁ r₂ h ↦ hv_not_J r₂ (h ▸ hu_in_J r₁)
  let S_unsplit := PW.filter fun I ↦ ∀ r : Fin t, (u r ∈ I ↔ v r ∈ I)
  let S_split := PW.filter fun I ↦ ¬ ∀ r : Fin t, (u r ∈ I ↔ v r ∈ I)
  have hsplit_zero : ∑ I ∈ S_split, (-1 : ℝ) ^ ((J ∩ I).card) = 0 := by
    let badSet (I : Finset (Fin n)) : Finset (Fin t) :=
      Finset.univ.filter fun r : Fin t ↦ ¬ (u r ∈ I ↔ v r ∈ I)
    have hbad_ne : ∀ I ∈ S_split, (badSet I).Nonempty := by
      intro I hI
      have h := (Finset.mem_filter.mp hI).2
      simp only [not_forall] at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let Φ (I : Finset (Fin n)) : Finset (Fin n) :=
      if h : (badSet I).Nonempty then
        let r₀ := (badSet I).min' h
        Finset.image (Equiv.swap (u r₀) (v r₀)) I
      else I
    have hbad_Φ : ∀ I ∈ S_split, badSet (Φ I) = badSet I := by
      intro I hI
      have hne := hbad_ne I hI
      let r₀ := (badSet I).min' hne
      have hΦ_eq : Φ I = Finset.image (Equiv.swap (u r₀) (v r₀)) I := by
        dsimp only [Φ, r₀]; simp only [hne, ↓reduceDIte]
      rw [hΦ_eq]
      ext r
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem_sw : ∀ z, z ∈ Finset.image (Equiv.swap (u r₀) (v r₀)) I ↔
          Equiv.swap (u r₀) (v r₀) z ∈ I := by
        intro z
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨w', hw', hEq⟩
          have : Equiv.swap (u r₀) (v r₀) z = w' := by
            rw [← hEq, Equiv.swap_apply_self]
          rwa [this]
        · intro hz
          exact ⟨Equiv.swap (u r₀) (v r₀) z, hz, Equiv.swap_apply_self _ _ _⟩
      by_cases hrr₀ : r = r₀
      · subst hrr₀
        rw [hmem_sw, hmem_sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
        tauto
      · have h1 : u r ≠ u r₀ := fun h ↦ hrr₀ (hu_inj h)
        have h2 : u r ≠ v r₀ := huv_disj r r₀
        have h3 : v r ≠ u r₀ := (huv_disj r₀ r).symm
        have h4 : v r ≠ v r₀ := fun h ↦ hrr₀ (hv_inj h)
        rw [hmem_sw, hmem_sw, Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne h3 h4]
    have hΦ_mem : ∀ I ∈ S_split, Φ I ∈ S_split := by
      intro I hI
      have hne := hbad_ne I hI
      let r₀ := (badSet I).min' hne
      have hΦ_eq : Φ I = Finset.image (Equiv.swap (u r₀) (v r₀)) I := by
        dsimp only [Φ, r₀]; simp only [hne, ↓reduceDIte]
      have hPW : I ∈ PW := (Finset.mem_filter.mp hI).1
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [hΦ_eq]
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ (Equiv.injective _),
          (Finset.mem_powersetCard.mp hPW).2]
      · obtain ⟨r, hr⟩ := hbad_Φ I hI ▸ hne
        intro hall
        exact (Finset.mem_filter.mp hr).2 (hall r)
    have hΦ_invol : ∀ I ∈ S_split, Φ (Φ I) = I := by
      intro I hI
      have hne := hbad_ne I hI
      have hne2 : (badSet (Φ I)).Nonempty := by rwa [hbad_Φ I hI]
      have hr_eq : (badSet (Φ I)).min' hne2 = (badSet I).min' hne := by
        congr 1; exact hbad_Φ I hI
      have hΦ1 : Φ I = Finset.image (Equiv.swap (u ((badSet I).min' hne))
          (v ((badSet I).min' hne))) I := by
        dsimp only [Φ]; simp only [hne, ↓reduceDIte]
      have hΦ2 : Φ (Φ I) = Finset.image (Equiv.swap (u ((badSet (Φ I)).min' hne2))
          (v ((badSet (Φ I)).min' hne2))) (Φ I) := by
        change (if h : (badSet (Φ I)).Nonempty then
          Finset.image (Equiv.swap (u ((badSet (Φ I)).min' h))
            (v ((badSet (Φ I)).min' h))) (Φ I) else Φ I) = _
        simp only [hne2, ↓reduceDIte]
      rw [hΦ2, hr_eq, hΦ1, Finset.image_image]
      ext z; simp [Finset.mem_image]
    have hΦ_neg : ∀ I ∈ S_split,
        (-1 : ℝ) ^ ((J ∩ Φ I).card) = -((-1 : ℝ) ^ ((J ∩ I).card)) := by
      intro I hI
      have hne := hbad_ne I hI
      let r₀ := (badSet I).min' hne
      have hr₀_split : ¬ (u r₀ ∈ I ↔ v r₀ ∈ I) :=
        (Finset.mem_filter.mp ((badSet I).min'_mem hne)).2
      have hΦ_eq : Φ I = Finset.image (Equiv.swap (u r₀) (v r₀)) I := by
        dsimp only [Φ, r₀]; simp only [hne, ↓reduceDIte]
      rw [hΦ_eq]
      have huJ : u r₀ ∈ J := hu_in_J r₀
      have hvJ : v r₀ ∉ J := hv_not_J r₀
      by_cases huI : u r₀ ∈ I
      · have hvI : v r₀ ∉ I := fun hv ↦ hr₀_split ⟨fun _ ↦ hv, fun _ ↦ huI⟩
        have hset : J ∩ Finset.image (Equiv.swap (u r₀) (v r₀)) I = (J ∩ I).erase (u r₀) := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨hzJ, w', hw', rfl⟩
            by_cases hw_u : w' = u r₀
            · subst hw_u; rw [Equiv.swap_apply_left] at hzJ; exact False.elim (hvJ hzJ)
            · by_cases hw_v : w' = v r₀
              · subst hw_v; exact False.elim (hvI hw')
              · rw [Equiv.swap_apply_of_ne_of_ne hw_u hw_v] at hzJ ⊢
                exact ⟨hw_u, hzJ, hw'⟩
          · rintro ⟨hzu, hzJ, hzI⟩
            have hzv : z ≠ v r₀ := fun h ↦ hvJ (h ▸ hzJ)
            exact ⟨hzJ, z, hzI, Equiv.swap_apply_of_ne_of_ne hzu hzv⟩
        have hu_JI : u r₀ ∈ J ∩ I := Finset.mem_inter.mpr ⟨huJ, huI⟩
        have hc : (J ∩ I).card = ((J ∩ I).erase (u r₀)).card + 1 :=
          (Finset.card_erase_add_one hu_JI).symm
        rw [hset, hc, pow_succ]
        ring
      · have hvI : v r₀ ∈ I := by tauto
        have hset : J ∩ Finset.image (Equiv.swap (u r₀) (v r₀)) I =
            insert (u r₀) (J ∩ I) := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨hzJ, w', hw', rfl⟩
            by_cases hw_v : w' = v r₀
            · subst hw_v; rw [Equiv.swap_apply_right]; exact Or.inl rfl
            · by_cases hw_u : w' = u r₀
              · subst hw_u; exact False.elim (huI hw')
              · rw [Equiv.swap_apply_of_ne_of_ne hw_u hw_v] at hzJ ⊢
                exact Or.inr ⟨hzJ, hw'⟩
          · rintro (rfl | ⟨hzJ, hzI⟩)
            · exact ⟨huJ, v r₀, hvI, Equiv.swap_apply_right _ _⟩
            · have hzu : z ≠ u r₀ := fun h ↦ huI (h ▸ hzI)
              have hzv : z ≠ v r₀ := fun h ↦ hvJ (h ▸ hzJ)
              exact ⟨hzJ, z, hzI, Equiv.swap_apply_of_ne_of_ne hzu hzv⟩
        have hu_not_JI : u r₀ ∉ J ∩ I := fun h ↦ huI (Finset.mem_inter.mp h).2
        rw [hset, Finset.card_insert_of_notMem hu_not_JI, pow_succ]
        ring
    have hsum_eq : ∑ I ∈ S_split, (-1 : ℝ) ^ ((J ∩ I).card) =
        ∑ I ∈ S_split, (-1 : ℝ) ^ ((J ∩ Φ I).card) := by
      symm
      exact Finset.sum_bij (fun I _ ↦ Φ I) hΦ_mem
        (fun I₁ hI₁ I₂ hI₂ hEq ↦ by
          have := congrArg Φ hEq
          rwa [hΦ_invol I₁ hI₁, hΦ_invol I₂ hI₂] at this)
        (fun J' hJ' ↦ ⟨Φ J', hΦ_mem J' hJ', hΦ_invol J' hJ'⟩)
        (fun _ _ ↦ rfl)
    have hsum_neg : ∑ I ∈ S_split, (-1 : ℝ) ^ ((J ∩ Φ I).card) =
        -(∑ I ∈ S_split, (-1 : ℝ) ^ ((J ∩ I).card)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hΦ_neg
    linarith
  have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := powersetCard_univ_card_pos hw_le
  rw [← Finset.sum_filter_add_sum_filter_not PW
    (fun I ↦ ∀ r : Fin t, (u r ∈ I ↔ v r ∈ I))]
  change |1 / (PW.card : ℝ) *
    (∑ I ∈ S_unsplit, (-1 : ℝ) ^ ((J ∩ I).card) +
      ∑ I ∈ S_split, (-1 : ℝ) ^ ((J ∩ I).card))| ≤ _
  rw [hsplit_zero, add_zero, abs_mul, abs_of_pos (by positivity)]
  have habs_sum : |∑ I ∈ S_unsplit, (-1 : ℝ) ^ ((J ∩ I).card)| ≤ (S_unsplit.card : ℝ) := by
    calc |∑ I ∈ S_unsplit, (-1 : ℝ) ^ ((J ∩ I).card)|
      _ ≤ ∑ I ∈ S_unsplit, |(-1 : ℝ) ^ ((J ∩ I).card)| := Finset.abs_sum_le_sum_abs _ _
      _ = (S_unsplit.card : ℝ) := by simp [abs_pow]
  have hunsplit := card_unsplit_powersetCard_le hn_small hw_lo hw_hi ht_le_128 u v
    hu_inj hv_inj huv_disj
  have hm_le_128t : m ≤ 128 * t := by
    dsimp [t]
    rcases le_total m (n / 128) with hle | hle
    · rw [Nat.min_eq_left hle]; omega
    · rw [Nat.min_eq_right hle]
      have hm_half : 2 * m ≤ n := by dsimp [m]; omega
      omega
  have hpow_le_ρ₂ : ((2047 / 2048 : ℝ)) ^ t ≤ ρ₂ ^ m := by
    have h1 : (2047 / 2048 : ℝ) ≤ Real.exp (-(1 / 2048 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2048 : ℝ))
      linarith
    calc ((2047 / 2048 : ℝ)) ^ t
      _ ≤ (Real.exp (-(1 / 2048 : ℝ))) ^ t :=
          pow_le_pow_left₀ (by norm_num) h1 t
      _ = Real.exp (-((t : ℝ) / 2048)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((m : ℝ) / 262144)) := by
          apply Real.exp_le_exp.mpr
          have hm_r : (m : ℝ) ≤ 128 * (t : ℝ) := by exact_mod_cast hm_le_128t
          linarith
      _ = ρ₂ ^ m := by
          dsimp [ρ₂]; rw [← Real.exp_nat_mul]; congr 1; ring
  calc (1 / (PW.card : ℝ)) * |∑ I ∈ S_unsplit, (-1 : ℝ) ^ ((J ∩ I).card)|
    _ ≤ (1 / (PW.card : ℝ)) * (S_unsplit.card : ℝ) :=
        mul_le_mul_of_nonneg_left habs_sum (by positivity)
    _ = (S_unsplit.card : ℝ) / (PW.card : ℝ) := by ring
    _ ≤ ((2047 / 2048 : ℝ)) ^ t := hunsplit
    _ ≤ ρ₂ ^ m := hpow_le_ρ₂
    _ = ρ₂ ^ (min (gridWeight α) (n - gridWeight α)) := by
        dsimp [m, k, J]; rw [gridWeight_eq_card_gridSupport]

/-- **Spherical small-set expansion over the Boolean cube `Fin n → ZMod 2`**
(Polyanskiy 2019 / Bafna–Srinivasan–Sudan Corollary 2.8 / Remark after Theorem 6.4):
for `w ≤ n` with `1 / 32 ≤ (w : ℝ) / n ≤ 31 / 32` and any subset `A : Finset (Fin n → ZMod 2)` of
density `δ = A.card / 2^n`, `sphericalSetCorr w A ≤ 2 * δ ^ (1 + 1 / 2 ^ 21)`. -/
theorem spherical_small_set_expansion_two {n w : ℕ}
    (hw_lo : (1 / 32 : ℝ) ≤ (w : ℝ) / n) (hw_hi : (w : ℝ) / n ≤ 31 / 32)
    (A : Finset (Fin n → ZMod 2)) :
    let δ : ℝ := (A.card : ℝ) / ((2 : ℝ) ^ n)
    sphericalSetCorr w A ≤ 2 * δ ^ (1 + (1 / (2097152 : ℝ))) := by
  classical
  intro δ
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hw_lo
    linarith
  have hw_le : w ≤ n := by
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have h := (div_le_iff₀ hn_r).mp (hw_hi.trans (by norm_num : (31 / 32 : ℝ) ≤ 1))
    exact_mod_cast (show (w : ℝ) ≤ (n : ℝ) by linarith)
  by_cases hA_empty : A = ∅
  · subst hA_empty
    have hexp_ne : (1 + (1 / (2097152 : ℝ))) ≠ 0 := by norm_num
    dsimp [δ, sphericalSetCorr]
    simp only [Finset.sum_const_zero, mul_zero, CharP.cast_eq_zero, zero_div]
    rw [Real.zero_rpow hexp_ne]
    norm_num
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
    have hδ_pos : 0 < δ := by
      have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x₀, hx₀⟩
      dsimp [δ]; positivity
    have hδ_le1 : δ ≤ 1 := by
      dsimp [δ]
      refine (div_le_one (by positivity)).mpr ?_
      have hle : A.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ A
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
      exact_mod_cast hle
    by_cases hn_small : n < 128
    · have hcorr_le_δ : sphericalSetCorr w A ≤ δ := by
        unfold sphericalSetCorr
        obtain ⟨y₀, hy₀⟩ := hammingSphere_nonempty (s := 2) (n := n) (w := w) (by omega) hw_le
        have hsph_pos : (0 : ℝ) < ((hammingSphere (s := 2) (n := n) w).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨y₀, hy₀⟩
        have hinner : ∀ x : Fin n → ZMod 2,
            (∑ y ∈ hammingSphere w, if x ∈ A ∧ x + y ∈ A then (1 : ℝ) else 0) ≤
              if x ∈ A then ((hammingSphere (s := 2) (n := n) w).card : ℝ) else 0 := by
          intro x
          by_cases hxA : x ∈ A
          · simp only [hxA, true_and, ↓reduceIte]
            calc (∑ y ∈ hammingSphere w, if x + y ∈ A then (1 : ℝ) else 0)
              _ ≤ ∑ _y ∈ hammingSphere w, (1 : ℝ) :=
                  Finset.sum_le_sum fun y _ ↦ by split_ifs <;> norm_num
              _ = ((hammingSphere (s := 2) (n := n) w).card : ℝ) := by simp
          · simp [hxA]
        calc (1 / (2 : ℝ) ^ n) * (1 / ((hammingSphere (s := 2) (n := n) w).card : ℝ)) *
              ∑ x : Fin n → ZMod 2, ∑ y ∈ hammingSphere w,
                if x ∈ A ∧ x + y ∈ A then (1 : ℝ) else 0
          _ ≤ (1 / (2 : ℝ) ^ n) * (1 / ((hammingSphere (s := 2) (n := n) w).card : ℝ)) *
                ∑ x : Fin n → ZMod 2,
                  if x ∈ A then ((hammingSphere (s := 2) (n := n) w).card : ℝ) else 0 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hinner x) (by positivity)
          _ = δ := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
              dsimp [δ]
              field_simp
      have hδ_ge : (2 : ℝ) ^ (-(127 : ℝ)) ≤ δ := by
        dsimp [δ]
        have hc1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x₀, hx₀⟩
        have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (127 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ (-(127 : ℝ))
          _ = 1 / ((2 : ℝ) ^ (127 : ℕ)) := by
              rw [Real.rpow_neg (by norm_num), inv_eq_one_div, ← Real.rpow_natCast]; norm_num
          _ ≤ 1 / ((2 : ℝ) ^ n) := one_div_le_one_div_of_le (by positivity) hpow_le
          _ ≤ (A.card : ℝ) / ((2 : ℝ) ^ n) := div_le_div_of_nonneg_right hc1 (by positivity)
      have h2_δ : 1 ≤ 2 * δ ^ (1 / (2097152 : ℝ)) := by
        have h1 : (2 : ℝ) ^ (-1 : ℝ) ≤ δ ^ (1 / (2097152 : ℝ)) := by
          calc (2 : ℝ) ^ (-1 : ℝ)
            _ ≤ ((2 : ℝ) ^ (-(127 : ℝ))) ^ (1 / (2097152 : ℝ)) := by
                rw [← Real.rpow_mul (by norm_num)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ ≤ δ ^ (1 / (2097152 : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hδ_ge (by norm_num)
        have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
        linarith
      have hrpow_split : δ ^ (1 + (1 / (2097152 : ℝ))) = δ * δ ^ (1 / (2097152 : ℝ)) := by
        rw [Real.rpow_add hδ_pos, Real.rpow_one]
      rw [hrpow_split]
      nlinarith
    · push Not at hn_small
      let PW := (Finset.univ : Finset (Fin n)).powersetCard w
      let ρ₂ : ℝ := Real.exp (-(1 / 262144 : ℝ))
      have hρ₂_pos : 0 < ρ₂ := Real.exp_pos _
      have heig_abs : ∀ α : Fin n → ZMod 2,
          |(1 / (PW.card : ℝ)) *
            ∑ I ∈ PW, (-1 / ((2 : ℝ) - 1)) ^ ((gridSupport α ∩ I).card)| ≤
            ρ₂ ^ (min (gridWeight α) (n - gridWeight α)) :=
        boolean_spherical_eigenvalue_abs_le hn_small hw_lo hw_hi hw_le
      rw [sphericalSetCorr_eq_sum_fourierCoeff le_rfl hw_le A]
      let f : (Fin n → ZMod 2) → ℝ := fun x ↦ if x ∈ A then 1 else 0
      let fc : (Fin n → ZMod 2) → ℂ := fun x ↦ (f x : ℂ)
      have hfc_eq : (fun x : Fin n → ZMod 2 ↦ if x ∈ A then (1 : ℂ) else 0) = fc := by
        ext x; dsimp [fc, f]; split_ifs <;> simp
      rw [hfc_eq]
      let g : (Fin n → ZMod 2) → ℝ := fun x ↦ ((-1 : ℝ) ^ gridWeight x) * f x
      let gc : (Fin n → ZMod 2) → ℂ := fun x ↦ (g x : ℂ)
      let ones : Fin n → ZMod 2 := fun _ ↦ 1
      have hstd_1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
        have hsq := sum_stdAddChar_mul (1 : ZMod 2)
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp only [hne, ↓reduceIte] at hsq
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)] at hsq
        simp only [mul_zero, mul_one, AddChar.map_zero_eq_one] at hsq
        linear_combination hsq
      have hchar_ones : ∀ x : Fin n → ZMod 2, gridChar ones x = ((-1 : ℂ) ^ gridWeight x) := by
        intro x
        rw [gridChar_eq_prod, gridWeight_eq_card_filter]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ x i ≠ 0)]
        have hp1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0),
            ZMod.stdAddChar (ones i * x i)) =
            (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card := by
          trans (∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0), (-1 : ℂ))
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hxi : x i = 1 := by
              have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
              have hZ2 : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
              exact hZ2 (x i) hne
            simp [ones, hxi, hstd_1]
          · simp
        have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ 0),
            ZMod.stdAddChar (ones i * x i)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
        rw [hp1, hp2, mul_one]
      have hgc_coeff : ∀ α : Fin n → ZMod 2,
          gridFourierCoeff gc (ones + α) = gridFourierCoeff fc α := by
        intro α
        rw [gridFourierCoeff_eq_sum, gridFourierCoeff_eq_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [gridChar_add_left, star_mul, hchar_ones x]
        have hreal : star ((-1 : ℂ) ^ gridWeight x) = (-1 : ℂ) ^ gridWeight x := by simp
        rw [hreal]
        dsimp [gc, g, fc]
        push_cast
        have hsq1 : ((-1 : ℂ) ^ gridWeight x) * ((-1 : ℂ) ^ gridWeight x) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; simp
        calc (-1 : ℂ) ^ gridWeight x * (f x : ℂ) * (star (gridChar α x) * (-1 : ℂ) ^ gridWeight x)
          _ = (((-1 : ℂ) ^ gridWeight x) * ((-1 : ℂ) ^ gridWeight x)) *
                ((f x : ℂ) * star (gridChar α x)) := by ring
          _ = (f x : ℂ) * star (gridChar α x) := by rw [hsq1, one_mul]
      have hwt_ones : ∀ α : Fin n → ZMod 2, gridWeight (ones + α) = n - gridWeight α := by
        intro α
        rw [gridWeight_eq_card_filter, gridWeight_eq_card_filter]
        have hcomp : (Finset.univ.filter fun i : Fin n ↦ (ones + α) i ≠ 0) =
            (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0)ᶜ := by
          ext i
          simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Pi.add_apply, ones]
          have hZ2 : ∀ b : ZMod 2, (1 + b ≠ 0) ↔ ¬ (b ≠ 0) := by decide
          exact hZ2 (α i)
        rw [hcomp, Finset.card_compl, Fintype.card_fin]
      let q₂ : ℝ := 2 + 1 / 524288
      have hq₂_ge2 : 2 ≤ q₂ := by dsimp [q₂]; norm_num
      have hρ₂_thresh : ρ₂ ≤ (1 / (q₂ - 1)) * (1 / (2 : ℝ)) ^ (1 - 2 / q₂) := by
        let ε₂ : ℝ := 1 / 524288
        have h1 : Real.exp (-ε₂) ≤ 1 / (q₂ - 1) := by
          have hq1 : q₂ - 1 = 1 + ε₂ := by dsimp [q₂, ε₂]; ring
          rw [hq1, Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by dsimp [ε₂]; norm_num)
            (by linarith [Real.add_one_le_exp ε₂])
        have h2 : Real.exp (-(ε₂ / 2)) ≤ (1 / (2 : ℝ)) ^ (1 - 2 / q₂) := by
          have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hu_le : 1 - 2 / q₂ ≤ ε₂ / 2 := by dsimp [q₂, ε₂]; norm_num
          have hu_pos : 0 ≤ 1 - 2 / q₂ := by dsimp [q₂]; norm_num
          calc Real.exp (-(ε₂ / 2))
            _ ≤ Real.exp (-(1 - 2 / q₂)) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp 1) ^ (-(1 - 2 / q₂)) := by
                rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
            _ ≤ (2 : ℝ) ^ (-(1 - 2 / q₂)) := by
                rw [Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_neg (by norm_num)]
                exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) h2_le_e hu_pos)
            _ = (1 / (2 : ℝ)) ^ (1 - 2 / q₂) := by
                rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        calc ρ₂ = Real.exp (-(1 / 262144 : ℝ)) := rfl
          _ ≤ Real.exp (-ε₂ + -(ε₂ / 2)) := Real.exp_le_exp.mpr (by dsimp [ε₂]; norm_num)
          _ = Real.exp (-ε₂) * Real.exp (-(ε₂ / 2)) := Real.exp_add _ _
          _ ≤ (1 / (q₂ - 1)) * (1 / (2 : ℝ)) ^ (1 - 2 / q₂) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (by dsimp [q₂]; positivity)
      have hexp₂_thresh : 1 + (1 / (2097152 : ℝ)) ≤ 2 - 2 / q₂ := by
        dsimp [q₂]; norm_num
      have hhyp_f := bernoulliNoise_hypercontractivity (s := 2) (n := n) le_rfl
        hq₂_ge2 hρ₂_pos.le hρ₂_thresh f
      have hhyp_g := bernoulliNoise_hypercontractivity (s := 2) (n := n) le_rfl
        hq₂_ge2 hρ₂_pos.le hρ₂_thresh g
      rw [bernoulliNoiseCorr_eq_sum_fourierCoeff] at hhyp_f hhyp_g
      have hnorm_eq : ∀ x : Fin n → ZMod 2,
          |g x| ^ (q₂ / (q₂ - 1)) = if x ∈ A then (1 : ℝ) else 0 := by
        intro x
        dsimp [g, f]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hp_pos : 0 < q₂ / (q₂ - 1) := by dsimp [q₂]; norm_num
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx, Real.zero_rpow hp_pos.ne']
      have hnorm_f_eq : ∀ x : Fin n → ZMod 2,
          |f x| ^ (q₂ / (q₂ - 1)) = if x ∈ A then (1 : ℝ) else 0 := by
        intro x
        dsimp [f]
        have hp_pos : 0 < q₂ / (q₂ - 1) := by dsimp [q₂]; norm_num
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx, Real.zero_rpow hp_pos.ne']
      simp_rw [hnorm_f_eq] at hhyp_f
      simp_rw [hnorm_eq] at hhyp_g
      have hsum_δ :
          (1 / (2 : ℝ) ^ n) * (∑ x : Fin n → ZMod 2, if x ∈ A then (1 : ℝ) else 0) = δ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp [δ]; ring
      push_cast at hhyp_f hhyp_g
      rw [hsum_δ] at hhyp_f hhyp_g
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun α : Fin n → ZMod 2 ↦ gridWeight α ≤ n / 2)]
      have hlow : (∑ α ∈ Finset.univ.filter (fun α : Fin n → ZMod 2 ↦ gridWeight α ≤ n / 2),
          ‖gridFourierCoeff fc α‖ ^ 2 *
            ((1 / (PW.card : ℝ)) * ∑ I ∈ PW, (-1 / ((2 : ℝ) - 1)) ^ ((gridSupport α ∩ I).card))) ≤
          δ ^ (2 - 2 / q₂) := by
        refine (Finset.sum_le_sum fun α hα ↦ ?_).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)).trans hhyp_f)
        have hle_half : gridWeight α ≤ n / 2 := (Finset.mem_filter.mp hα).2
        have hmin : min (gridWeight α) (n - gridWeight α) = gridWeight α :=
          Nat.min_eq_left (by omega)
        have he := (le_abs_self _).trans (heig_abs α)
        rw [hmin] at he
        exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
      have hhigh : (∑ α ∈ Finset.univ.filter (fun α : Fin n → ZMod 2 ↦ ¬ gridWeight α ≤ n / 2),
          ‖gridFourierCoeff fc α‖ ^ 2 *
            ((1 / (PW.card : ℝ)) * ∑ I ∈ PW, (-1 / ((2 : ℝ) - 1)) ^ ((gridSupport α ∩ I).card))) ≤
          δ ^ (2 - 2 / q₂) := by
        calc ∑ α ∈ Finset.univ.filter (fun α : Fin n → ZMod 2 ↦ ¬ gridWeight α ≤ n / 2),
              ‖gridFourierCoeff fc α‖ ^ 2 *
                ((1 / (PW.card : ℝ)) * ∑ I ∈ PW, (-1 / ((2 : ℝ) - 1)) ^ ((gridSupport α ∩ I).card))
          _ ≤ ∑ α ∈ Finset.univ.filter (fun α : Fin n → ZMod 2 ↦ ¬ gridWeight α ≤ n / 2),
                ‖gridFourierCoeff gc (ones + α)‖ ^ 2 * ρ₂ ^ gridWeight (ones + α) := by
              refine Finset.sum_le_sum fun α hα ↦ ?_
              have hgt_half : ¬ gridWeight α ≤ n / 2 := (Finset.mem_filter.mp hα).2
              have hle_n : gridWeight α ≤ n := by
                rw [gridWeight_eq_card_gridSupport]
                simpa using Finset.card_le_univ (gridSupport α)
              have hmin : min (gridWeight α) (n - gridWeight α) = n - gridWeight α :=
                Nat.min_eq_right (by omega)
              have he := (le_abs_self _).trans (heig_abs α)
              rw [hmin, ← hwt_ones α] at he
              rw [hgc_coeff α]
              exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
          _ ≤ ∑ β : Fin n → ZMod 2, ‖gridFourierCoeff gc β‖ ^ 2 * ρ₂ ^ gridWeight β := by
              calc ∑ α ∈ Finset.univ.filter (fun α : Fin n → ZMod 2 ↦ ¬ gridWeight α ≤ n / 2),
                    ‖gridFourierCoeff gc (ones + α)‖ ^ 2 * ρ₂ ^ gridWeight (ones + α)
                _ ≤ ∑ α : Fin n → ZMod 2,
                      ‖gridFourierCoeff gc (ones + α)‖ ^ 2 * ρ₂ ^ gridWeight (ones + α) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun _ _ _ ↦ by positivity)
                _ = ∑ β : Fin n → ZMod 2, ‖gridFourierCoeff gc β‖ ^ 2 * ρ₂ ^ gridWeight β :=
                    Fintype.sum_equiv (Equiv.addLeft ones) _ _ (fun _ ↦ rfl)
          _ ≤ δ ^ (2 - 2 / q₂) := hhyp_g
      have hδ_pow_le : δ ^ (2 - 2 / q₂) ≤ δ ^ (1 + (1 / (2097152 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hexp₂_thresh
      linarith

-- Sanity witness: spherical small-set expansion on `(Fin 32 → ZMod 3)` at `w = 1`.
example (A : Finset (Fin 32 → ZMod 3)) :
    sphericalSetCorr 1 A ≤
      2 * ((A.card : ℝ) / ((3 : ℝ) ^ 32)) ^ (1 + 1 / (16384 * Real.logb 2 3)) :=
  spherical_small_set_expansion_ge_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) A

end PaperLib.FourierAnalysis
