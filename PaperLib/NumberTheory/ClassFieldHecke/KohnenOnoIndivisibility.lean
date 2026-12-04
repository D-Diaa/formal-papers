/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.FundamentalDiscriminant
import PaperLib.NumberTheory.ClassFieldHecke.GaussThreeSquares
import PaperLib.NumberTheory.ClassFieldHecke.KohnenOnoForm
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanOrder

/-!
# Kohnen–Ono Indivisibility of Imaginary Quadratic Class Numbers

This file proves the Kohnen–Ono lower bound `≫ √N / log N` for the number of negative fundamental
discriminants `-Δ ∈ (-N, 0)` with `p ∤ h(-Δ)` for every prime `p ≠ 3` (the case `p = 3` follows
directly from the Davenport–Heilbronn `3`-torsion average).

## Main statements

* `TauCeti.KohnenOnoIndivisibility.kohnenOno_indivisibility_ne_three`: for every prime `p ≠ 3`,
  there exist `c > 0` and `N₀ ≥ 2` such that for all `N ≥ N₀`,
  `c * (√N / log N) ≤ #{0 < Δ < N | IsFundamentalDiscr (-Δ) ∧ ¬ (p ∣ #(primitiveReducedForms Δ))}`.
-/

public section

open Finset TauCeti.GaussThreeSquares TauCeti.KohnenOnoForm TauCeti.SoundararajanOrder
open scoped BigOperators

namespace TauCeti.KohnenOnoIndivisibility

/-! ### Part 1: The case `p = 2` via the sign-flip involution on reduced forms -/

private lemma odd_card_primitiveReducedForms_of_prime_mod_four {q : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 3) : Odd (TauCeti.primitiveReducedForms q).card := by
  classical
  have hq0 : q ≠ 0 := hq.ne_zero
  set S := TauCeti.primitiveReducedForms q
  let isAmb : BinaryQuadraticForm ℤ → Prop := fun f ↦ f.b = 0 ∨ f.b = f.a ∨ f.a = f.c
  set F := S.filter isAmb
  set T := S.filter fun f ↦ ¬ isAmb f
  have hST : S.card = F.card + T.card := (Finset.card_filter_add_card_filter_not isAmb).symm
  -- First show `T.card` is even by pairing `b > 0` with `b < 0`.
  set Tpos := T.filter fun f ↦ 0 < f.b
  set Tneg := T.filter fun f ↦ f.b < 0
  have hT_split : T.card = Tpos.card + Tneg.card := by
    have hdisj : Disjoint Tpos Tneg := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext f
    simp only [Tpos, Tneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hf
      have hna : ¬ isAmb f := (Finset.mem_filter.mp hf).2
      have hb0 : f.b ≠ 0 := fun h ↦ hna (Or.inl h)
      rcases lt_or_gt_of_ne hb0 with hlt | hgt
      · exact Or.inr ⟨hf, hlt⟩
      · exact Or.inl ⟨hf, hgt⟩
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
  have hT_eq : Tpos.card = Tneg.card := by
    refine Finset.card_bij (fun f _ ↦ BinaryQuadraticForm.mk f.a (-f.b) f.c) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hfT, hbpos⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfS, hna⟩ := Finset.mem_filter.mp hfT
      obtain ⟨hdisc, hred, hprim⟩ := (TauCeti.mem_primitiveReducedForms hq0).mp hfS
      rw [TauCeti.isReducedForm_iff] at hred
      have hba : f.b ≠ f.a := fun h ↦ hna (Or.inr (Or.inl h))
      have hac : f.a ≠ f.c := fun h ↦ hna (Or.inr (Or.inr h))
      have hle1 : f.b ≤ f.a := by
        have := hred.1; rw [abs_of_pos hbpos] at this; exact this
      have hlt1 : f.b < f.a := by omega
      have hlt2 : f.a < f.c := by omega
      have hmemS : BinaryQuadraticForm.mk f.a (-f.b) f.c ∈ S := by
        rw [TauCeti.mem_primitiveReducedForms hq0]
        refine ⟨?_, ?_, ?_⟩
        · simpa [BinaryQuadraticForm.discrim, discrim] using hdisc
        · rw [TauCeti.isReducedForm_iff]
          refine ⟨by simp [abs_of_pos hbpos]; omega, hred.2.1, fun h ↦ ?_⟩
          simp only [abs_neg, abs_of_pos hbpos] at h
          omega
        · rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def] at hprim ⊢
          simpa using hprim
      have hna' : ¬ isAmb (BinaryQuadraticForm.mk f.a (-f.b) f.c) := by
        rintro (h | h | h) <;> dsimp at h <;> omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmemS, hna'⟩, by dsimp; omega⟩
    · intro f₁ _ f₂ _ h
      simp only [BinaryQuadraticForm.mk.injEq] at h
      cases f₁; cases f₂; simp only [BinaryQuadraticForm.mk.injEq] at h ⊢
      exact ⟨h.1, by omega, h.2.2⟩
    · intro g hg
      obtain ⟨hgT, hbneg⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgS, hna⟩ := Finset.mem_filter.mp hgT
      obtain ⟨hdisc, hred, hprim⟩ := (TauCeti.mem_primitiveReducedForms hq0).mp hgS
      rw [TauCeti.isReducedForm_iff] at hred
      have habs : |g.b| < g.a := by
        rcases lt_or_eq_of_le hred.1 with hlt | heq
        · exact hlt
        · have := hred.2.2 (Or.inl heq); omega
      have hac : g.a < g.c := lt_of_le_of_ne hred.2.1 fun h ↦ hna (Or.inr (Or.inr h))
      refine ⟨BinaryQuadraticForm.mk g.a (-g.b) g.c, ?_, ?_⟩
      · have hmemS : BinaryQuadraticForm.mk g.a (-g.b) g.c ∈ S := by
          rw [TauCeti.mem_primitiveReducedForms hq0]
          refine ⟨?_, ?_, ?_⟩
          · simpa [BinaryQuadraticForm.discrim, discrim] using hdisc
          · rw [TauCeti.isReducedForm_iff]
            refine ⟨by simpa using hred.1, hred.2.1, fun h ↦ ?_⟩
            simp only [abs_neg] at h
            omega
          · rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def] at hprim ⊢
            simpa using hprim
        have hna' : ¬ isAmb (BinaryQuadraticForm.mk g.a (-g.b) g.c) := by
          rintro (h | h | h) <;> dsimp at h
          · omega
          · rw [abs_of_neg hbneg] at habs; omega
          · omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmemS, hna'⟩, by dsimp; omega⟩
      · cases g; simp
  -- Next show `F = {⟨1, 1, (q + 1) / 4⟩}`, so `F.card = 1`.
  let f₀ : BinaryQuadraticForm ℤ := ⟨1, 1, (((q + 1) / 4 : ℕ) : ℤ)⟩
  have hF_eq : F = {f₀} := by
    ext f
    simp only [F, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hfS, hamb⟩
      obtain ⟨hdisc, hred, _⟩ := (TauCeti.mem_primitiveReducedForms hq0).mp hfS
      rw [TauCeti.isReducedForm_iff] at hred
      rw [BinaryQuadraticForm.discrim, discrim] at hdisc
      have ha_pos : 0 < f.a := by
        have hqpos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq.pos
        have ha0 : 0 ≤ f.a := le_trans (abs_nonneg f.b) hred.1
        rcases eq_or_lt_of_le ha0 with haeq | hpos
        · have hb0 : f.b = 0 := abs_eq_zero.mp (le_antisymm (haeq ▸ hred.1) (abs_nonneg _))
          rw [← haeq, hb0] at hdisc; linarith
        · exact hpos
      rcases hamb with hb0 | hba | hac
      · -- `f.b = 0` gives `4 * a * c = q`, contradicting `q % 4 = 3`.
        rw [hb0] at hdisc
        have h4 : (4 : ℤ) ∣ (q : ℤ) := ⟨f.a * f.c, by linarith⟩
        omega
      · -- `f.b = f.a` gives `a * (4 * c - a) = q`, forcing `a = 1`.
        have hprod : f.a * (4 * f.c - f.a) = q := by rw [hba] at hdisc; nlinarith
        have ha_nat : f.a.natAbs ∣ q := by
          refine ⟨(4 * f.c - f.a).natAbs, ?_⟩
          have h1 : (f.a.natAbs : ℤ) = f.a := Int.natAbs_of_nonneg ha_pos.le
          have h2 : ((4 * f.c - f.a).natAbs : ℤ) = 4 * f.c - f.a :=
            Int.natAbs_of_nonneg (by omega)
          exact_mod_cast (by rw [h1, h2]; exact hprod.symm :
            (q : ℤ) = (f.a.natAbs : ℤ) * ((4 * f.c - f.a).natAbs : ℤ))
        rcases hq.eq_one_or_self_of_dvd _ ha_nat with ha1 | haq
        · have hfa1 : f.a = 1 := by omega
          have hfb1 : f.b = 1 := by omega
          have hfc : f.c = (((q + 1) / 4 : ℕ) : ℤ) := by
            rw [hfa1, hfb1] at hdisc; omega
          cases f; simp only [f₀, BinaryQuadraticForm.mk.injEq] at hfa1 hfb1 hfc ⊢
          exact ⟨hfa1, hfb1, hfc⟩
        · have hfa_q : f.a = q := by omega
          have : 3 * f.a ≤ 4 * f.c - f.a := by omega
          have hq3 : 3 ≤ q := by omega
          nlinarith
      · -- `f.a = f.c` gives `(2a - b)(2a + b) = q`, forcing `a = b = c = 1` and `q = 3`.
        have hb0 : 0 ≤ f.b := hred.2.2 (Or.inr hac)
        have hba_le : f.b ≤ f.a := by
          have := hred.1; rw [abs_of_nonneg hb0] at this; exact this
        have hprod : (2 * f.a - f.b) * (2 * f.a + f.b) = q := by rw [← hac] at hdisc; nlinarith
        have hd1 : (2 * f.a - f.b).natAbs ∣ q := by
          refine ⟨(2 * f.a + f.b).natAbs, ?_⟩
          have h1 : ((2 * f.a - f.b).natAbs : ℤ) = 2 * f.a - f.b :=
            Int.natAbs_of_nonneg (by omega)
          have h2 : ((2 * f.a + f.b).natAbs : ℤ) = 2 * f.a + f.b :=
            Int.natAbs_of_nonneg (by omega)
          exact_mod_cast (by rw [h1, h2]; exact hprod.symm :
            (q : ℤ) = ((2 * f.a - f.b).natAbs : ℤ) * ((2 * f.a + f.b).natAbs : ℤ))
        rcases hq.eq_one_or_self_of_dvd _ hd1 with h1 | hself
        · have hdiff : 2 * f.a - f.b = 1 := by omega
          have hfa1 : f.a = 1 := by omega
          have hfb1 : f.b = 1 := by omega
          have hfc1 : f.c = 1 := by omega
          have hq3 : q = 3 := by rw [hfa1, hfb1, hfc1] at hdisc; omega
          cases f; simp only [f₀, BinaryQuadraticForm.mk.injEq] at hfa1 hfb1 hfc1 ⊢
          exact ⟨hfa1, hfb1, by omega⟩
        · have hdiff : 2 * f.a - f.b = q := by omega
          have : 2 ≤ 2 * f.a + f.b := by omega
          nlinarith
    · rintro rfl
      refine ⟨?_, Or.inr (Or.inl rfl)⟩
      rw [TauCeti.mem_primitiveReducedForms hq0]
      refine ⟨?_, ?_, ?_⟩
      · simp only [f₀, BinaryQuadraticForm.discrim, discrim]; omega
      · rw [TauCeti.isReducedForm_iff]
        refine ⟨by simp [f₀], by simp only [f₀]; omega, fun _ ↦ by simp [f₀]⟩
      · rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def]
        simp [f₀]
  refine ⟨Tpos.card, ?_⟩
  rw [hST, hF_eq, Finset.card_singleton, hT_split, hT_eq]
  omega

private lemma kohnenOno_indivisibility_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
        ((((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).filter
          (fun Δ : ℕ ↦ ¬ (2 ∣ (TauCeti.primitiveReducedForms Δ).card))).card : ℝ) := by
  obtain ⟨N₁, hN₁_ge, hdyadic⟩ :=
    exists_card_primes_dyadic 4 3 (by decide : IsUnit (3 : ZMod 4))
  refine ⟨1 / 16, by norm_num, N₁ + 2, by omega, fun N hN ↦ ?_⟩
  set M := N - 1
  have hM_ge : N₁ ≤ M := by omega
  have hM16 : 16 ≤ M := by omega
  have hsub :
      ((Finset.Icc (M / 2) M).filter (fun q ↦ q.Prime ∧ q % 4 = 3)) ⊆
        ((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).filter
          (fun Δ : ℕ ↦ ¬ (2 ∣ (TauCeti.primitiveReducedForms Δ).card)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hq ⊢
    obtain ⟨⟨hqlo, hqhi⟩, hqp, hq4⟩ := hq
    have hfund : Int.IsFundamentalDiscr (-(q : ℤ)) := by
      have hsf : Squarefree (-(q : ℤ)) := (Int.squarefree_natCast.mpr hqp.squarefree).neg
      have hmod : (-(q : ℤ)) % 4 = 1 := by omega
      have hfd := Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant hsf
      rw [Multiquadratic.fundamentalDiscriminant_def, ite_eq_left hmod] at hfd
      exact hfd
    have hndvd : ¬ (2 ∣ (TauCeti.primitiveReducedForms q).card) := by
      intro hdvd
      obtain ⟨k, hk⟩ := odd_card_primitiveReducedForms_of_prime_mod_four hqp hq4
      obtain ⟨m, hm⟩ := hdvd
      omega
    exact ⟨⟨⟨by omega, by omega⟩, hfund⟩, hndvd⟩
  have hcard_le :
      (((Finset.Icc (M / 2) M).filter (fun q ↦ q.Prime ∧ q % 4 = 3)).card : ℝ) ≤
        ((((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).filter
          (fun Δ : ℕ ↦ ¬ (2 ∣ (TauCeti.primitiveReducedForms Δ).card))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hdy := hdyadic M hM_ge
  have hφ4 : Nat.totient 4 = 2 := by decide
  rw [hφ4] at hdy
  have hMN : (N : ℝ) / 2 ≤ (M : ℝ) := by
    have : N ≤ 2 * M := by omega
    have hR : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast this
    linarith
  have hMleN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : M ≤ N)
  have hMpos : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hMpos
  have hlog_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hMleN
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlogM_pos hlog_le
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq (by positivity)
  have hfrac : (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ (M : ℝ) / Real.log (M : ℝ) := by
    calc (N : ℝ) / (2 * Real.log (N : ℝ))
        = ((N : ℝ) / 2) / Real.log (N : ℝ) := by ring
      _ ≤ (M : ℝ) / Real.log (N : ℝ) := div_le_div_of_nonneg_right hMN hlogN_pos.le
      _ ≤ (M : ℝ) / Real.log (M : ℝ) := div_le_div_of_nonneg_left (by positivity) hlogM_pos hlog_le
  calc (1 / 16 : ℝ) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ))
      ≤ (1 / 16 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
        gcongr
    _ = (1 / (4 * (2 : ℝ))) * ((N : ℝ) / (2 * Real.log (N : ℝ))) := by ring
    _ ≤ (1 / (4 * (2 : ℝ))) * ((M : ℝ) / Real.log (M : ℝ)) := by gcongr
    _ ≤ (((Finset.Icc (M / 2) M).filter (fun q ↦ q.Prime ∧ q % 4 = 3)).card : ℝ) := by
        simpa using hdy
    _ ≤ _ := hcard_le


/-! ### Part 5: From `r3 (q * m)` to class-number indivisibility and dyadic prime counting -/

private lemma exists_sq_mul_squarefree (n : ℕ) (hn : 0 < n) :
    ∃ s r : ℕ, Squarefree s ∧ n = s * r ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hsf, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨d, hd, hdsq⟩ := hsf
      obtain ⟨k, hk⟩ := hdsq
      have hd_ge2 : 2 ≤ d := hd.two_le
      have hk_pos : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [mul_zero] at hk; omega
        · exact Nat.pos_of_ne_zero hk0
      have hk_lt : k < n := by
        have : d * d ≥ 4 := by nlinarith
        nlinarith
      obtain ⟨s, r, hssf, hksr⟩ := ih k hk_lt hk_pos
      refine ⟨s, d * r, hssf, ?_⟩
      rw [hk, hksr]; ring

private lemma exists_fundDiscr_ndvd_of_prime {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q % p = 2 % p) :
    ∃ D : ℕ, 0 < D ∧ D < 4 * q ^ 2 ∧ q ∣ D ∧
      Int.IsFundamentalDiscr (-(D : ℤ)) ∧ ¬ (p ∣ (TauCeti.primitiveReducedForms D).card) := by
  obtain ⟨m, hm1, hmq, hndvd⟩ := exists_ndvd_r3_mul hp hp5 hq hq5 hqp
  have hqm_pos : 0 < q * m := by positivity
  obtain ⟨s, r, hssf, hqmsr⟩ := exists_sq_mul_squarefree (q * m) hqm_pos
  have hq_not_dvd_r : ¬ q ∣ r := by
    intro hqr
    have hq2 : q ^ 2 ∣ q * m := by
      rw [hqmsr]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqr 2) s
    have hqm : q ∣ m := by
      rw [sq] at hq2
      exact (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
    have := Nat.le_of_dvd (by omega) hqm
    omega
  have hq_dvd_s : q ∣ s := by
    have hq_dvd : q ∣ s * r ^ 2 := hqmsr ▸ dvd_mul_right q m
    rcases hq.dvd_mul.mp hq_dvd with hqs | hqr2
    · exact hqs
    · exact absurd (hq.dvd_of_dvd_pow hqr2) hq_not_dvd_r
  have hs_pos : 0 < s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [zero_mul] at hqmsr; omega
    · exact Nat.pos_of_ne_zero hs0
  have hs_ge5 : 5 ≤ s := le_trans hq5 (Nat.le_of_dvd hs_pos hq_dvd_s)
  have hr_pos : 0 < r := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp at hqmsr; omega
    · exact Nat.pos_of_ne_zero hr0
  have hs_le : s ≤ q * m := by
    have : 1 ≤ r ^ 2 := by nlinarith
    nlinarith
  set D := (Multiquadratic.fundamentalDiscriminant (-(s : ℤ))).natAbs
  have hD_eq : D = if s % 4 = 3 then s else 4 * s := by
    dsimp [D]; rw [Multiquadratic.fundamentalDiscriminant_def]
    by_cases h : s % 4 = 3
    · rw [ite_eq_left (by omega : (-(s : ℤ)) % 4 = 1), ite_eq_left h]; omega
    · rw [ite_eq_right (by omega : (-(s : ℤ)) % 4 ≠ 1), ite_eq_right h]; omega
  have hD5 : 5 ≤ D := by rw [hD_eq]; split_ifs <;> omega
  have hD_lt : D < 4 * q ^ 2 := by
    have h4s : D ≤ 4 * s := by rw [hD_eq]; split_ifs <;> omega
    nlinarith
  have hq_dvd_D : q ∣ D := by
    rw [hD_eq]; split_ifs
    · exact hq_dvd_s
    · exact dvd_mul_of_dvd_right hq_dvd_s 4
  have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) := by
    have hneg : -(D : ℤ) = Multiquadratic.fundamentalDiscriminant (-(s : ℤ)) := by
      dsimp [D]; rw [Multiquadratic.fundamentalDiscriminant_def]; split_ifs <;> omega
    rw [hneg]
    exact Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
      (Int.squarefree_natCast.mpr hssf).neg
  have hdvd_r3 := card_primitiveReducedForms_dvd_r3 hqm_pos hssf hqmsr hD5
  refine ⟨D, by omega, hD_lt, hq_dvd_D, hfund, fun hpdvd ↦ hndvd (dvd_trans hpdvd hdvd_r3)⟩

private lemma kohnenOno_indivisibility_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
        ((((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).filter
          (fun Δ : ℕ ↦ ¬ (p ∣ (TauCeti.primitiveReducedForms Δ).card))).card : ℝ) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2unit : IsUnit (2 : ZMod p) := by
    change IsUnit ((2 : ℕ) : ZMod p)
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  obtain ⟨M₀, hM₀_ge, hdyadic⟩ := exists_card_primes_dyadic p 2 h2unit
  set M₁ := max M₀ 200
  have hM₁_200 : 200 ≤ M₁ := le_max_right M₀ 200
  refine ⟨1 / (24 * (p : ℝ)), by positivity, 16 * M₁ ^ 2, by nlinarith,
    fun N hN ↦ ?_⟩
  set M := Nat.sqrt N / 2
  have hsqrtN : 4 * M₁ ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    nlinarith
  have hM_ge_M₁ : 2 * M₁ ≤ M := by omega
  have hM_ge_M₀ : M₀ ≤ M := le_trans (le_max_left M₀ 200) (by omega)
  have hM_ge200 : 200 ≤ M := le_trans (le_max_right M₀ 200) (by omega)
  have h4M2_le : 4 * M ^ 2 ≤ N := by
    have h1 : 2 * M ≤ Nat.sqrt N := by omega
    have h2 : (2 * M) ^ 2 ≤ Nat.sqrt N ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : Nat.sqrt N ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
    nlinarith
  have hN_lt_cube : N < (M / 2) ^ 3 := by
    have hN_lt : N < (Nat.sqrt N + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt N; nlinarith
    have hsq : Nat.sqrt N ≤ 2 * M + 1 := by omega
    have hN_le : N < (2 * M + 2) ^ 2 := by nlinarith
    have hM2_ge : 100 ≤ M / 2 := by omega
    have h2M2 : 2 * M + 2 ≤ 5 * (M / 2) := by omega
    have hsq3 : (2 * M + 2) ^ 2 ≤ 25 * (M / 2) ^ 2 := by nlinarith
    have hcube : 25 * (M / 2) ^ 2 < (M / 2) ^ 3 := by nlinarith
    omega
  set Qset := (Finset.Icc (M / 2) M).filter (fun q ↦ q.Prime ∧ q % p = 2 % p)
  set Iset := ((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).filter
    (fun Δ : ℕ ↦ ¬ (p ∣ (TauCeti.primitiveReducedForms Δ).card))
  have hchoose : ∀ q ∈ Qset, ∃ D ∈ Iset, q ∣ D := by
    intro q hq
    simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hqlo, hqhi⟩, hqp, hqmod⟩ := hq
    have hq5 : 5 ≤ q := by omega
    obtain ⟨D, hDpos, hDlt, hqD, hDfund, hDndvd⟩ :=
      exists_fundDiscr_ndvd_of_prime hp hp5 hqp hq5 hqmod
    have hDltN : D < N := by
      have : q ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hqhi 2
      nlinarith
    refine ⟨D, ?_, hqD⟩
    simp only [Iset, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨⟨hDpos, hDltN⟩, hDfund⟩, hDndvd⟩
  let f : ℕ → ℕ := fun q ↦ if h : q ∈ Qset then Classical.choose (hchoose q h) else 0
  have hf_mem : ∀ q ∈ Qset, f q ∈ Iset := fun q hq ↦ by
    dsimp [f]; rw [dite_eq_left hq]; exact (Classical.choose_spec (hchoose q hq)).1
  have hf_dvd : ∀ q ∈ Qset, q ∣ f q := fun q hq ↦ by
    dsimp [f]; rw [dite_eq_left hq]; exact (Classical.choose_spec (hchoose q hq)).2
  -- Each fiber `{q ∈ Qset | f q = D}` has cardinality at most `2` since `(M / 2) ^ 3 > N > D`.
  have hfiber_le : ∀ D ∈ Iset, (Qset.filter fun q ↦ f q = D).card ≤ 2 := by
    intro D hD
    have hDpos : 0 < D := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1).1
    have hDltN : D < N := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1).2
    by_contra hgt
    have hge3 : 3 ≤ (Qset.filter fun q ↦ f q = D).card := by omega
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hge3
    have hprod_dvd : (∏ q ∈ s, q) ∣ D := by
      refine Finset.prod_primes_dvd D (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hs_sub hq)).1).2.1.prime
      · have hqmem := Finset.mem_filter.mp (hs_sub hq)
        exact hqmem.2 ▸ hf_dvd q hqmem.1
    have hprod_ge : (M / 2) ^ 3 ≤ ∏ q ∈ s, q := by
      calc (M / 2) ^ 3 = ∏ _q ∈ s, (M / 2) := by rw [Finset.prod_const, hs_card]
        _ ≤ ∏ q ∈ s, q := Finset.prod_le_prod fun q hq ↦
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hs_sub hq)).1).1).1
    have hprod_le : ∏ q ∈ s, q ≤ D := Nat.le_of_dvd hDpos hprod_dvd
    omega
  have hQset_le : Qset.card ≤ 2 * Iset.card := by
    have hsum : Qset.card = ∑ D ∈ Iset, (Qset.filter fun q ↦ f q = D).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hq ↦ ⟨f q, hf_mem q hq, hq, rfl⟩, fun ⟨_, _, hq, _⟩ ↦ hq⟩
      · intro D₁ _ D₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro q h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum]
    calc ∑ D ∈ Iset, (Qset.filter fun q ↦ f q = D).card
        ≤ ∑ _D ∈ Iset, 2 := Finset.sum_le_sum hfiber_le
      _ = 2 * Iset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdy := hdyadic M hM_ge_M₀
  have hφ_le : (Nat.totient p : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.totient_le p
  have hφ_pos : (0 : ℝ) < (Nat.totient p : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hM_ge_sqrt : Real.sqrt (N : ℝ) / 3 ≤ (M : ℝ) := by
    have h1 : (Nat.sqrt N : ℝ) ≤ 2 * (M : ℝ) + 1 := by
      exact_mod_cast (by omega : Nat.sqrt N ≤ 2 * M + 1)
    have h2 : Real.sqrt (N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
      have hlt : (N : ℝ) < ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (by have := Nat.lt_succ_sqrt N; nlinarith : N < (Nat.sqrt N + 1) ^ 2)
      have := Real.sqrt_le_sqrt hlt.le
      rw [Real.sqrt_sq (by positivity)] at this
      simpa using this
    have hM200R : (200 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge200
    linarith
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by nlinarith : M ≤ N)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  have hlog_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hM_le_N
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlogM_pos hlog_le
  have hQset_leR : (Qset.card : ℝ) ≤ 2 * (Iset.card : ℝ) := by exact_mod_cast hQset_le
  have hfrac : (Real.sqrt (N : ℝ) / 3) / Real.log (N : ℝ) ≤ (M : ℝ) / Real.log (M : ℝ) :=
    (div_le_div_of_nonneg_right hM_ge_sqrt hlogN_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hlogM_pos hlog_le)
  have hinv_le : 1 / (4 * (p : ℝ)) ≤ 1 / (4 * (Nat.totient p : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hQset_ge : (1 / (12 * (p : ℝ))) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤ (Qset.card : ℝ) :=
    calc (1 / (12 * (p : ℝ))) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ))
        = (1 / (4 * (p : ℝ))) * ((Real.sqrt (N : ℝ) / 3) / Real.log (N : ℝ)) := by ring
      _ ≤ (1 / (4 * (Nat.totient p : ℝ))) * ((M : ℝ) / Real.log (M : ℝ)) :=
          mul_le_mul hinv_le hfrac (by positivity) (by positivity)
      _ ≤ (Qset.card : ℝ) := hdy
  calc (1 / (24 * (p : ℝ))) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ))
      = (1 / 2) * ((1 / (12 * (p : ℝ))) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ))) := by ring
    _ ≤ (1 / 2) * (Qset.card : ℝ) := by linarith
    _ ≤ (Iset.card : ℝ) := by linarith

/-- **Kohnen–Ono indivisibility lower bound for all primes `p ≠ 3`**: there exist `c > 0` and
`N₀ ≥ 2` such that for all `N ≥ N₀`, at least `c * √N / log N` negative fundamental discriminants
`-Δ ∈ (-N, 0)` satisfy `p ∤ #(primitiveReducedForms Δ)`. -/
theorem kohnenOno_indivisibility_ne_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
        ((((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).filter
          (fun Δ : ℕ ↦ ¬ (p ∣ (TauCeti.primitiveReducedForms Δ).card))).card : ℝ) := by
  by_cases hp2 : p = 2
  · subst hp2; exact kohnenOno_indivisibility_two
  · have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      have hne4 : p ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      omega
    exact kohnenOno_indivisibility_ge_five hp hp5

end TauCeti.KohnenOnoIndivisibility
