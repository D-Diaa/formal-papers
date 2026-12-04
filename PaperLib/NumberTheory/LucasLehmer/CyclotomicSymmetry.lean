/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LehmerSequence.Cyclotomic
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge

import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Int.Basic

/-!
# Symmetries, Discriminant Dichotomy, and Low-Index Cyclotomic Lehmer Evaluations

This module develops structural symmetries, the real-versus-unit-circle discriminant dichotomy,
low-index closed forms, and the unordered Lucas-pair integrality bridge for the complex and integer
cyclotomic evaluations $\phi_n(\alpha, \beta)$ attached to Lehmer pairs (`IsLehmerPair`) and Lucas
pairs (`IsLucasPair`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **$i$-rotation and sign-flip invariance**: $(i\zeta, i\eta, -c_1, -c_2)$ is a Lehmer pair with
   $\phi_n(i\gamma, i\delta) = i^{\varphi(n)} \phi_n(\gamma, \delta)$ and
   $\phi_n(-c_1, -c_2) = (-1)^{\varphi(n)/2} \phi_n(c_1, c_2)$ ($n \ge 3$).
2. **Root-swap symmetry**: $\phi_n(\delta, \gamma) = \phi_n(\gamma, \delta)$ for all
   $\gamma, \delta \in \mathbb{C}$ and $n \ge 2$.
3. **Discriminant dichotomy**: $c_1 (c_1 - 4 c_2) < 0$ forces $|\eta| = |\zeta| = \sqrt{|c_2|}$,
   while $c_1 (c_1 - 4 c_2) > 0$ forces strict dominance $|\eta| < |\zeta|$.
4. **Low-index evaluations and Lucas bridge**: explicit formulas for $\phi_n(c_1, c_2)$ at
   $n \in \{3, 4, 5, 6, 8, 10, 12\}$ and $(\phi_n(P^2, Q) : \mathbb{C}) = \phi_n(\gamma, \delta)$
   for arbitrary (unordered) Lucas pairs ($n \ge 3$).

## Main results

* `PaperLib.NumberTheory.LucasLehmer.isLehmerPair_I_mul`,
  `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicComplex_I_mul`,
  `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicInt_neg_neg`,
  `PaperLib.NumberTheory.LucasLehmer.natAbs_lehmerCyclotomicInt_neg_neg`.
* `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicComplex_comm`.
* `PaperLib.NumberTheory.LucasLehmer.norm_eta_eq_norm_zeta_of_mul_disc_neg`,
  `PaperLib.NumberTheory.LucasLehmer.norm_eta_lt_norm_zeta_of_mul_disc_pos`.
* `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicInt_three`,
  `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicInt_four`,
  `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicInt_five`,
  `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicInt_six`,
  `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicInt_eight`,
  `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicInt_ten`,
  `PaperLib.NumberTheory.LucasLehmer.lehmerCyclotomicInt_twelve`,
  `PaperLib.NumberTheory.LucasLehmer.cast_lehmerCyclotomicInt_of_isLucasPair`.

## References

* D. H. Lehmer, *An extended theory of Lucas' functions*, Ann. of Math. (2) **31** (1930),
  419–448. DOI: `10.2307/1968235`.
* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, Section 2.
  DOI: `10.1515/crll.2001.080`.
-/

public section

namespace PaperLib.NumberTheory.LucasLehmer

open Finset

section Symmetries

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

/-- $i$-rotation of a Lehmer pair: if $(\zeta, \eta, c_1, c_2)$ is a Lehmer pair, then
$(i \zeta, i \eta, -c_1, -c_2)$ is also a Lehmer pair. -/
theorem isLehmerPair_I_mul [hP : IsLehmerPair ζ η c₁ c₂] :
    IsLehmerPair (Complex.I * ζ) (Complex.I * η) (-c₁) (-c₂) := by
  refine ⟨?_, ?_, neg_ne_zero.mpr hP.c1_ne_zero, neg_ne_zero.mpr hP.c2_ne_zero, ?_, ?_, ?_⟩
  · calc (Complex.I * ζ + Complex.I * η) ^ 2
        = Complex.I ^ 2 * (ζ + η) ^ 2 := by ring
      _ = (-1) * (c₁ : ℂ) := by rw [Complex.I_sq, hP.add_sq_eq]
      _ = ((-c₁ : ℤ) : ℂ) := by push_cast; ring
  · calc (Complex.I * ζ) * (Complex.I * η)
        = Complex.I ^ 2 * (ζ * η) := by ring
      _ = (-1) * (c₂ : ℂ) := by rw [Complex.I_sq, hP.mul_eq]
      _ = ((-c₂ : ℤ) : ℂ) := by push_cast; ring
  · simpa [Int.natAbs_neg] using hP.coprime_c1_c2
  · simpa [norm_mul, Complex.norm_I] using hP.norm_eta_le_norm_zeta
  · intro m hm
    rw [mul_div_mul_left _ _ Complex.I_ne_zero]
    exact hP.div_pow_ne_one hm

private lemma card_Icc_coprime_eq_totient {n : ℕ} (hn : 1 ≤ n) :
    ((Icc 1 n).filter (fun h ↦ Nat.Coprime h n)).card = n.totient := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · decide
  · rw [Nat.totient_eq_card_coprime]
    refine congrArg Finset.card ?_
    ext h
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hcop⟩
      refine ⟨?_, hcop.symm⟩
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exfalso; rw [Nat.coprime_self] at hcop; omega
      · exact hlt'
    · rintro ⟨hlt', hcop⟩
      refine ⟨⟨?_, hlt'.le⟩, hcop.symm⟩
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · exfalso; rw [Nat.coprime_zero_right] at hcop; omega
      · exact hpos

/-- Scaling `lehmerCyclotomicComplex` by $i$ multiplies $\phi_n(\gamma, \delta)$ by
$i^{\varphi(n)}$ for every $\gamma, \delta \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
theorem lehmerCyclotomicComplex_I_mul (γ δ : ℂ) (n : ℕ) :
    lehmerCyclotomicComplex (Complex.I * γ) (Complex.I * δ) n =
      Complex.I ^ n.totient * lehmerCyclotomicComplex γ δ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [lehmerCyclotomicComplex_def, lehmerCyclotomicComplex_def]
    have hfact : ∀ h ∈ (Icc 1 n).filter (fun h ↦ Nat.Coprime h n),
        Complex.I * γ -
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * (Complex.I * δ) =
        Complex.I * (γ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * δ) := by
      intro h _; ring
    rw [Finset.prod_congr rfl hfact, Finset.prod_mul_distrib, Finset.prod_const,
      card_Icc_coprime_eq_totient hn]

variable (ζ η) in
/-- Sign-flip identity for `lehmerCyclotomicInt`: for any Lehmer pair $(\zeta, \eta, c_1, c_2)$
and $n \ge 3$, $\phi_n(-c_1, -c_2) = (-1)^{\varphi(n) / 2} \phi_n(c_1, c_2)$. -/
theorem lehmerCyclotomicInt_neg_neg [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn : 3 ≤ n) :
    lehmerCyclotomicInt (-c₁) (-c₂) n =
      (-1) ^ (n.totient / 2) * lehmerCyclotomicInt c₁ c₂ n := by
  have : IsLehmerPair (Complex.I * ζ) (Complex.I * η) (-c₁) (-c₂) := isLehmerPair_I_mul
  apply Int.cast_injective (α := ℂ)
  rw [IsLehmerPair.cast_lehmerCyclotomicInt (Complex.I * ζ) (Complex.I * η) (-c₁) (-c₂) hn,
    lehmerCyclotomicComplex_I_mul, Int.cast_mul,
    IsLehmerPair.cast_lehmerCyclotomicInt ζ η c₁ c₂ hn]
  congr 1
  obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < n)
  have hk' : n.totient = 2 * k := by omega
  rw [hk', Nat.mul_div_cancel_left k (by decide : 0 < 2), pow_mul, Complex.I_sq]
  push_cast
  rfl

variable (ζ η) in
/-- Sign-flip invariance of the absolute integer cyclotomic Lehmer number:
$|\phi_n(-c_1, -c_2)| = |\phi_n(c_1, c_2)|$ for any Lehmer pair and every $n \in \mathbb{N}$. -/
theorem natAbs_lehmerCyclotomicInt_neg_neg [IsLehmerPair ζ η c₁ c₂] (n : ℕ) :
    (lehmerCyclotomicInt (-c₁) (-c₂) n).natAbs = (lehmerCyclotomicInt c₁ c₂ n).natAbs := by
  by_cases hn : 3 ≤ n
  · rw [lehmerCyclotomicInt_neg_neg ζ η hn, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  · interval_cases n <;> simp

/-- Root-swap symmetry of `lehmerCyclotomicComplex`: for all $\gamma, \delta \in \mathbb{C}$ and
every integer $n \ge 2$, $\phi_n(\delta, \gamma) = \phi_n(\gamma, \delta)$. -/
theorem lehmerCyclotomicComplex_comm (γ δ : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    lehmerCyclotomicComplex δ γ n = lehmerCyclotomicComplex γ δ n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [add_comm]
  · set S : Finset ℕ := (Icc 1 n).filter (fun h ↦ Nat.Coprime h n)
    have hmem_sub : ∀ h ∈ S, n - h ∈ S := by
      intro h hh
      simp only [S, mem_filter, mem_Icc] at hh ⊢
      obtain ⟨⟨h1, hle⟩, hcop⟩ := hh
      have hlt : h < n := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [Nat.coprime_self] at hcop; omega
        · exact hlt
      exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left hle).mpr hcop⟩
    have hexp_mul : ∀ h ∈ S,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n - h : ℕ) : ℂ) / (n : ℂ)) = 1 := by
      intro h hh
      have hle : h ≤ n := (mem_Icc.mp (mem_filter.mp hh).1).2
      rw [← Complex.exp_add]
      have hsum :
          2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ) +
            2 * Real.pi * Complex.I * ((n - h : ℕ) : ℂ) / (n : ℂ) =
          2 * Real.pi * Complex.I := by
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hle]
        field_simp [hn0]
        ring
      rw [hsum, Complex.exp_two_pi_mul_I]
    rw [lehmerCyclotomicComplex_def, lehmerCyclotomicComplex_def]
    have hrewrite : ∀ h ∈ S,
        δ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * γ =
          (-Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ))) *
            (γ - Complex.exp (2 * Real.pi * Complex.I * ((n - h : ℕ) : ℂ) / (n : ℂ)) * δ) := by
      intro h hh
      have hm := hexp_mul h hh
      calc δ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * γ
          = 1 * δ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * γ := by ring
        _ = (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((n - h : ℕ) : ℂ) / (n : ℂ))) * δ -
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * γ := by rw [hm]
        _ = (-Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ))) *
              (γ - Complex.exp (2 * Real.pi * Complex.I * ((n - h : ℕ) : ℂ) / (n : ℂ)) * δ) := by
            ring
    change ∏ h ∈ S, (δ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * γ) =
      ∏ h ∈ S, (γ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * δ)
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib]
    have hprod_bij :
        ∏ h ∈ S, (γ - Complex.exp (2 * Real.pi * Complex.I * ((n - h : ℕ) : ℂ) / (n : ℂ)) * δ) =
          ∏ h ∈ S, (γ - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) * δ) := by
      refine Finset.prod_bij (fun h _ ↦ n - h) hmem_sub ?_ ?_ (fun _ _ ↦ rfl)
      · intro a ha b hb hab
        have ha_le : a ≤ n := (mem_Icc.mp (mem_filter.mp ha).1).2
        have hb_le : b ≤ n := (mem_Icc.mp (mem_filter.mp hb).1).2
        omega
      · intro b hb
        have hb_le : b ≤ n := (mem_Icc.mp (mem_filter.mp hb).1).2
        exact ⟨n - b, hmem_sub b hb, by omega⟩
    rw [hprod_bij]
    have hpref :
        ∏ h ∈ S, (-Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ))) = 1 := by
      rw [Finset.prod_neg, ← Complex.exp_sum]
      have hcard : S.card = n.totient := card_Icc_coprime_eq_totient (by omega)
      obtain ⟨k, hk⟩ := Nat.totient_even hgt
      have hk' : S.card = 2 * k := by omega
      have hneg1 : (-1 : ℂ) ^ S.card = 1 := by rw [hk', pow_mul]; norm_num
      have hsum_nat : 2 * ∑ h ∈ S, h = S.card * n := by
        have hbij : ∑ h ∈ S, (n - h) = ∑ h ∈ S, h := by
          refine Finset.sum_bij (fun h _ ↦ n - h) hmem_sub ?_ ?_ (fun _ _ ↦ rfl)
          · intro a ha b hb hab
            have ha_le : a ≤ n := (mem_Icc.mp (mem_filter.mp ha).1).2
            have hb_le : b ≤ n := (mem_Icc.mp (mem_filter.mp hb).1).2
            omega
          · intro b hb
            have hb_le : b ≤ n := (mem_Icc.mp (mem_filter.mp hb).1).2
            exact ⟨n - b, hmem_sub b hb, by omega⟩
        have hadd : ∑ h ∈ S, h + ∑ h ∈ S, (n - h) = ∑ h ∈ S, n := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h hh ↦ ?_
          have hle : h ≤ n := (mem_Icc.mp (mem_filter.mp hh).1).2
          omega
        rw [hbij, Finset.sum_const, smul_eq_mul] at hadd
        omega
      have hsum_eq : ∑ h ∈ S, h = k * n := by
        rw [hk'] at hsum_nat
        linarith
      have hexp1 :
          Complex.exp (∑ h ∈ S, (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ))) = 1 := by
        have hsum_c :
            ∑ h ∈ S, (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) =
              (k : ℂ) * (2 * Real.pi * Complex.I) := by
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpull :
              ∑ h ∈ S, (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) =
                (2 * Real.pi * Complex.I / (n : ℂ)) * ∑ h ∈ S, (h : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ by ring
          rw [hpull, ← Nat.cast_sum, hsum_eq, Nat.cast_mul]
          field_simp [hn0]
        rw [hsum_c]
        simpa [mul_comm] using Complex.exp_nat_mul_two_pi_mul_I k
      rw [hneg1, hexp1, one_mul]
    rw [hpref, one_mul]

/-- Unit-circle discriminant characterization for Lehmer pairs: whenever $c_1 (c_1 - 4 c_2) < 0$,
the characteristic roots satisfy $|\eta| = |\zeta|$ and $|\zeta|^2 = |c_2|$. -/
theorem norm_eta_eq_norm_zeta_of_mul_disc_neg [hP : IsLehmerPair ζ η c₁ c₂]
    (hneg : c₁ * (c₁ - 4 * c₂) < 0) :
    ‖η‖ = ‖ζ‖ ∧ ‖ζ‖ ^ 2 = (c₂.natAbs : ℝ) := by
  have hsum_sq : ζ ^ 2 + η ^ 2 = ((c₁ - 2 * c₂ : ℤ) : ℂ) := by
    have : ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) := by ring
    rw [this, hP.add_sq_eq, hP.mul_eq]; push_cast; ring
  have hdiff_sq : (ζ ^ 2 - η ^ 2) ^ 2 = ((c₁ * (c₁ - 4 * c₂) : ℤ) : ℂ) := by
    have : (ζ ^ 2 - η ^ 2) ^ 2 = (ζ + η) ^ 2 * ((ζ + η) ^ 2 - 4 * (ζ * η)) := by ring
    rw [this, hP.add_sq_eq, hP.mul_eq]; push_cast; ring
  set w : ℂ := ζ ^ 2 - η ^ 2
  have hw_im : (w ^ 2).im = 0 := by rw [hdiff_sq]; simp
  have hw_re : (w ^ 2).re < 0 := by rw [hdiff_sq, Complex.intCast_re]; exact_mod_cast hneg
  have hw_re_zero : w.re = 0 := by
    have him : 2 * w.re * w.im = 0 := by
      have := hw_im; simp only [sq, Complex.mul_im] at this; linarith
    have hre : w.re * w.re - w.im * w.im < 0 := by simpa [sq, Complex.mul_re] using hw_re
    rcases mul_eq_zero.mp him with h2re | him0
    · linarith
    · rw [him0, mul_zero, sub_zero] at hre; nlinarith [sq_nonneg w.re]
  have hre_eq : (ζ ^ 2).re = (η ^ 2).re := by
    have : (ζ ^ 2 - η ^ 2).re = 0 := hw_re_zero
    rw [Complex.sub_re] at this; linarith
  have him_eq : (ζ ^ 2).im = -(η ^ 2).im := by
    have : (ζ ^ 2 + η ^ 2).im = 0 := by rw [hsum_sq]; simp
    rw [Complex.add_im] at this; linarith
  have hconj : star (ζ ^ 2) = η ^ 2 := by
    apply Complex.ext
    · rw [Complex.star_def, Complex.conj_re, hre_eq]
    · rw [Complex.star_def, Complex.conj_im, him_eq, neg_neg]
  have hnorm_sq : ‖η‖ ^ 2 = ‖ζ‖ ^ 2 := by
    rw [← norm_pow, ← norm_pow, ← hconj, norm_star]
  have hnorm_eq : ‖η‖ = ‖ζ‖ := by nlinarith [norm_nonneg η, norm_nonneg ζ]
  refine ⟨hnorm_eq, ?_⟩
  have hmul_norm : ‖ζ‖ * ‖η‖ = (c₂.natAbs : ℝ) := by
    rw [← norm_mul, hP.mul_eq, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
  calc ‖ζ‖ ^ 2 = ‖ζ‖ * ‖ζ‖ := sq ‖ζ‖
    _ = ‖ζ‖ * ‖η‖ := by rw [hnorm_eq]
    _ = (c₂.natAbs : ℝ) := hmul_norm

/-- Strict root-dominance characterization for Lehmer pairs: whenever $c_1 (c_1 - 4 c_2) > 0$,
the characteristic roots satisfy strict dominance $|\eta| < |\zeta|$. -/
theorem norm_eta_lt_norm_zeta_of_mul_disc_pos [hP : IsLehmerPair ζ η c₁ c₂]
    (hpos : 0 < c₁ * (c₁ - 4 * c₂)) :
    ‖η‖ < ‖ζ‖ := by
  have hsum_sq : ζ ^ 2 + η ^ 2 = ((c₁ - 2 * c₂ : ℤ) : ℂ) := by
    have : ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) := by ring
    rw [this, hP.add_sq_eq, hP.mul_eq]; push_cast; ring
  have hdiff_sq : (ζ ^ 2 - η ^ 2) ^ 2 = ((c₁ * (c₁ - 4 * c₂) : ℤ) : ℂ) := by
    have : (ζ ^ 2 - η ^ 2) ^ 2 = (ζ + η) ^ 2 * ((ζ + η) ^ 2 - 4 * (ζ * η)) := by ring
    rw [this, hP.add_sq_eq, hP.mul_eq]; push_cast; ring
  set w : ℂ := ζ ^ 2 - η ^ 2
  have hw_im : (w ^ 2).im = 0 := by rw [hdiff_sq]; simp
  have hw_re : 0 < (w ^ 2).re := by rw [hdiff_sq, Complex.intCast_re]; exact_mod_cast hpos
  have hw_im_zero : w.im = 0 := by
    have him : 2 * w.re * w.im = 0 := by
      have := hw_im; simp only [sq, Complex.mul_im] at this; linarith
    have hre : 0 < w.re * w.re - w.im * w.im := by simpa [sq, Complex.mul_re] using hw_re
    rcases mul_eq_zero.mp him with h2re | him0
    · have hre0 : w.re = 0 := by linarith
      rw [hre0, mul_zero, zero_sub] at hre; nlinarith [sq_nonneg w.im]
    · exact him0
  have hzeta_sq_im : (ζ ^ 2).im = 0 := by
    have h1 : (ζ ^ 2 + η ^ 2).im = 0 := by rw [hsum_sq]; simp
    have h2 : (ζ ^ 2 - η ^ 2).im = 0 := hw_im_zero
    rw [Complex.add_im] at h1; rw [Complex.sub_im] at h2; linarith
  have heta_sq_im : (η ^ 2).im = 0 := by
    have h1 : (ζ ^ 2 + η ^ 2).im = 0 := by rw [hsum_sq]; simp
    rw [Complex.add_im, hzeta_sq_im, zero_add] at h1; exact h1
  refine lt_of_le_of_ne hP.norm_eta_le_norm_zeta fun heq ↦ ?_
  have hnorm_sq : ‖η ^ 2‖ = ‖ζ ^ 2‖ := by rw [norm_pow, norm_pow, heq]
  have habs : |(η ^ 2).re| = |(ζ ^ 2).re| := by
    have h1 : η ^ 2 = ((η ^ 2).re : ℂ) := Complex.ext rfl (by simp [heta_sq_im])
    have h2 : ζ ^ 2 = ((ζ ^ 2).re : ℂ) := Complex.ext rfl (by simp [hzeta_sq_im])
    rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at hnorm_sq
    exact hnorm_sq
  rcases abs_eq_abs.mp habs with hre_eq | hre_neg
  · exact IsLehmerPair.zeta_sq_ne_eta_sq c₁ c₂
      (Complex.ext hre_eq.symm (by rw [hzeta_sq_im, heta_sq_im]))
  · have hsq_neg : ζ ^ 2 = -(η ^ 2) :=
      Complex.ext (by simp [hre_neg]) (by simp [hzeta_sq_im, heta_sq_im])
    have hη_ne : η ≠ 0 := IsLehmerPair.eta_ne_zero ζ η c₁ c₂
    have hpow4 : (ζ / η) ^ 4 = 1 := by
      have hdiv2 : (ζ / η) ^ 2 = -1 := by
        rw [div_pow, hsq_neg, neg_div, div_self (pow_ne_zero 2 hη_ne)]
      calc (ζ / η) ^ 4 = ((ζ / η) ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hdiv2]
        _ = 1 := by norm_num
    exact hP.div_pow_ne_one (m := 4) (by decide) hpow4

end Symmetries

section LowIndexAndLucasBridge

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Evaluation $\phi_3 = c_1 - c_2$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_three [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 3 = c₁ - c₂ := by
  have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η (c₁ := c₁) (c₂ := c₂)
    (n := 3) (by decide)
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hdiv] at h
  simpa [lehmerSeqInt_three] using h

variable (ζ η) in
/-- Evaluation $\phi_4 = c_1 - 2 c_2$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_four [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 4 = c₁ - 2 * c₂ := by
  have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η (c₁ := c₁) (c₂ := c₂)
    (n := 4) (by decide)
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hdiv] at h
  simpa [lehmerSeqInt_four] using h

variable (ζ η) in
/-- Evaluation $\phi_5 = c_1^2 - 3 c_1 c_2 + c_2^2$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_five [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 5 = c₁ ^ 2 - 3 * c₁ * c₂ + c₂ ^ 2 := by
  have hu5 : lehmerSeqInt c₁ c₂ 5 = c₁ ^ 2 - 3 * c₁ * c₂ + c₂ ^ 2 := by
    rw [lehmerSeqInt_add_two_of_odd c₁ c₂ (n := 3) (by decide), lehmerSeqInt_four,
      lehmerSeqInt_three]; ring
  have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η (c₁ := c₁) (c₂ := c₂)
    (n := 5) (by decide)
  have hdiv : (5 : ℕ).divisors = {1, 5} := by decide
  rw [hdiv] at h
  simpa [hu5] using h

variable (ζ η) in
/-- Evaluation $\phi_6 = c_1 - 3 c_2$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_six [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 6 = c₁ - 3 * c₂ := by
  have hu6 : lehmerSeqInt c₁ c₂ 6 = (c₁ - c₂) * (c₁ - 3 * c₂) := by
    have hdup := IsLehmerPair.lehmerSeqInt_two_mul ζ η (c₁ := c₁) (c₂ := c₂) 3
    have hv3 : lehmerCompanionInt c₁ c₂ 3 = c₁ - 3 * c₂ := by
      rw [lehmerCompanionInt_add_two_of_odd c₁ c₂ (n := 1) odd_one, lehmerCompanionInt_two,
        lehmerCompanionInt_one]; ring
    rw [lehmerSeqInt_three, hv3] at hdup; exact hdup
  have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η (c₁ := c₁) (c₂ := c₂)
    (n := 6) (by decide)
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [hdiv] at h
  simp only [prod_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, prod_singleton, lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
    one_mul, lehmerCyclotomicInt_three ζ η] at h
  rw [hu6] at h
  have hu3_ne : c₁ - c₂ ≠ 0 := by
    rw [← lehmerSeqInt_three c₁ c₂]; exact IsLehmerPair.lehmerSeqInt_ne_zero ζ η (by decide)
  exact mul_left_cancel₀ hu3_ne h

variable (ζ η) in
/-- Evaluation $\phi_8 = (c_1 - 2 c_2)^2 - 2 c_2^2$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_eight [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 8 = (c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2 := by
  have hu8 : lehmerSeqInt c₁ c₂ 8 = (c₁ - 2 * c₂) * ((c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2) := by
    have hdup := IsLehmerPair.lehmerSeqInt_two_mul ζ η (c₁ := c₁) (c₂ := c₂) 4
    have hv4 := IsLehmerPair.lehmerCompanionInt_two_mul_of_even ζ η (c₁ := c₁) (c₂ := c₂)
      (k := 2) (by decide)
    rw [lehmerCompanionInt_two] at hv4; rw [lehmerSeqInt_four, hv4] at hdup; exact hdup
  have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η (c₁ := c₁) (c₂ := c₂)
    (n := 8) (by decide)
  have hdiv : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  rw [hdiv] at h
  simp only [prod_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, prod_singleton, lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
    one_mul, lehmerCyclotomicInt_four ζ η] at h
  rw [hu8] at h
  have hu4_ne : c₁ - 2 * c₂ ≠ 0 := by
    rw [← lehmerSeqInt_four c₁ c₂]; exact IsLehmerPair.lehmerSeqInt_ne_zero ζ η (by decide)
  exact mul_left_cancel₀ hu4_ne h

variable (ζ η) in
/-- Evaluation $\phi_{10} = c_1^2 - 5 c_1 c_2 + 5 c_2^2$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_ten [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 10 = c₁ ^ 2 - 5 * c₁ * c₂ + 5 * c₂ ^ 2 := by
  have hv3 : lehmerCompanionInt c₁ c₂ 3 = c₁ - 3 * c₂ := by
    rw [lehmerCompanionInt_add_two_of_odd c₁ c₂ (n := 1) odd_one, lehmerCompanionInt_two,
      lehmerCompanionInt_one]; ring
  have hv4 : lehmerCompanionInt c₁ c₂ 4 = c₁ ^ 2 - 4 * c₁ * c₂ + 2 * c₂ ^ 2 := by
    rw [lehmerCompanionInt_add_two_of_even c₁ c₂ (n := 2) (by decide), hv3,
      lehmerCompanionInt_two]; ring
  have hv5 : lehmerCompanionInt c₁ c₂ 5 = c₁ ^ 2 - 5 * c₁ * c₂ + 5 * c₂ ^ 2 := by
    rw [lehmerCompanionInt_add_two_of_odd c₁ c₂ (n := 3) (by decide), hv4, hv3]; ring
  have hu10 : lehmerSeqInt c₁ c₂ 10 =
      lehmerSeqInt c₁ c₂ 5 * (c₁ ^ 2 - 5 * c₁ * c₂ + 5 * c₂ ^ 2) := by
    have hdup := IsLehmerPair.lehmerSeqInt_two_mul ζ η (c₁ := c₁) (c₂ := c₂) 5
    rw [hv5] at hdup; exact hdup
  have hu5 : lehmerSeqInt c₁ c₂ 5 = c₁ ^ 2 - 3 * c₁ * c₂ + c₂ ^ 2 := by
    rw [lehmerSeqInt_add_two_of_odd c₁ c₂ (n := 3) (by decide), lehmerSeqInt_four,
      lehmerSeqInt_three]; ring
  have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η (c₁ := c₁) (c₂ := c₂)
    (n := 10) (by decide)
  have hdiv : (10 : ℕ).divisors = {1, 2, 5, 10} := by decide
  rw [hdiv] at h
  simp only [prod_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, prod_singleton, lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
    one_mul, lehmerCyclotomicInt_five ζ η] at h
  rw [hu10, hu5] at h
  have hu5_ne : c₁ ^ 2 - 3 * c₁ * c₂ + c₂ ^ 2 ≠ 0 := by
    rw [← hu5]; exact IsLehmerPair.lehmerSeqInt_ne_zero ζ η (by decide)
  exact mul_left_cancel₀ hu5_ne h

variable (ζ η) in
/-- Evaluation $\phi_{12} = c_1^2 - 4 c_1 c_2 + c_2^2$ for any Lehmer pair. -/
theorem lehmerCyclotomicInt_twelve [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 12 = c₁ ^ 2 - 4 * c₁ * c₂ + c₂ ^ 2 := by
  have hv3 : lehmerCompanionInt c₁ c₂ 3 = c₁ - 3 * c₂ := by
    rw [lehmerCompanionInt_add_two_of_odd c₁ c₂ (n := 1) odd_one, lehmerCompanionInt_two,
      lehmerCompanionInt_one]; ring
  have hv4 : lehmerCompanionInt c₁ c₂ 4 = c₁ ^ 2 - 4 * c₁ * c₂ + 2 * c₂ ^ 2 := by
    rw [lehmerCompanionInt_add_two_of_even c₁ c₂ (n := 2) (by decide), hv3,
      lehmerCompanionInt_two]; ring
  have hv5 : lehmerCompanionInt c₁ c₂ 5 = c₁ ^ 2 - 5 * c₁ * c₂ + 5 * c₂ ^ 2 := by
    rw [lehmerCompanionInt_add_two_of_odd c₁ c₂ (n := 3) (by decide), hv4, hv3]; ring
  have hv6 : lehmerCompanionInt c₁ c₂ 6 = (c₁ - 2 * c₂) * (c₁ ^ 2 - 4 * c₁ * c₂ + c₂ ^ 2) := by
    rw [lehmerCompanionInt_add_two_of_even c₁ c₂ (n := 4) (by decide), hv5, hv4]; ring
  have hu6 : lehmerSeqInt c₁ c₂ 6 = (c₁ - c₂) * (c₁ - 3 * c₂) := by
    have hdup := IsLehmerPair.lehmerSeqInt_two_mul ζ η (c₁ := c₁) (c₂ := c₂) 3
    rw [lehmerSeqInt_three, hv3] at hdup; exact hdup
  have hu12 : lehmerSeqInt c₁ c₂ 12 =
      ((c₁ - c₂) * ((c₁ - 2 * c₂) * (c₁ - 3 * c₂))) * (c₁ ^ 2 - 4 * c₁ * c₂ + c₂ ^ 2) := by
    have hdup := IsLehmerPair.lehmerSeqInt_two_mul ζ η (c₁ := c₁) (c₂ := c₂) 6
    rw [hu6, hv6] at hdup; linarith [hdup]
  have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt ζ η (c₁ := c₁) (c₂ := c₂)
    (n := 12) (by decide)
  have hdiv : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  rw [hdiv] at h
  simp only [prod_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, prod_singleton, lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
    one_mul, lehmerCyclotomicInt_three ζ η, lehmerCyclotomicInt_four ζ η,
    lehmerCyclotomicInt_six ζ η] at h
  rw [hu12] at h
  have hpre : (c₁ - c₂) * ((c₁ - 2 * c₂) * (c₁ - 3 * c₂)) ≠ 0 := by
    have h3 : c₁ - c₂ ≠ 0 := by
      rw [← lehmerSeqInt_three c₁ c₂]; exact IsLehmerPair.lehmerSeqInt_ne_zero ζ η (by decide)
    have h4 : c₁ - 2 * c₂ ≠ 0 := by
      rw [← lehmerSeqInt_four c₁ c₂]; exact IsLehmerPair.lehmerSeqInt_ne_zero ζ η (by decide)
    have h6 : c₁ - 3 * c₂ ≠ 0 := by
      rw [← lehmerCyclotomicInt_six ζ η]; exact IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 6
    exact mul_ne_zero h3 (mul_ne_zero h4 h6)
  have h' : ((c₁ - c₂) * ((c₁ - 2 * c₂) * (c₁ - 3 * c₂))) * lehmerCyclotomicInt c₁ c₂ 12 =
      ((c₁ - c₂) * ((c₁ - 2 * c₂) * (c₁ - 3 * c₂))) * (c₁ ^ 2 - 4 * c₁ * c₂ + c₂ ^ 2) := by
    linarith [h]
  exact mul_left_cancel₀ hpre h'

/-- Integrality bridge for arbitrary (unordered) Lucas pairs: for any `IsLucasPair γ δ P Q` and
$n \ge 3$, $(\phi_n(P^2, Q) : \mathbb{C}) = \phi_n(\gamma, \delta)$. -/
theorem cast_lehmerCyclotomicInt_of_isLucasPair {γ δ : ℂ} {P Q : ℤ} [IsLucasPair γ δ P Q]
    {n : ℕ} (hn : 3 ≤ n) :
    (lehmerCyclotomicInt (P ^ 2) Q n : ℂ) = lehmerCyclotomicComplex γ δ n := by
  obtain ⟨ζ, η, hord, hLP⟩ := IsLucasPair.exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  rw [@IsLehmerPair.cast_lehmerCyclotomicInt ζ η (P ^ 2) Q hLP n hn]
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact lehmerCyclotomicComplex_comm γ δ (by omega)

-- Non-vacuity witness: Fibonacci Lehmer pair satisfies strict dominance (disc > 0),
-- sign-flip invariance, and Φ_12(1, -1) = 6.
example :
    ‖fibLehmerEta‖ < ‖fibLehmerZeta‖ ∧
      lehmerCyclotomicInt 1 (-1) 12 = 6 ∧
      (lehmerCyclotomicInt (-1) 1 12).natAbs = 6 := by
  have h12 : lehmerCyclotomicInt 1 (-1) 12 = 6 := by
    rw [lehmerCyclotomicInt_twelve fibLehmerZeta fibLehmerEta]; norm_num
  refine ⟨norm_eta_lt_norm_zeta_of_mul_disc_pos (c₁ := 1) (c₂ := -1) (by decide), h12, ?_⟩
  have h := natAbs_lehmerCyclotomicInt_neg_neg fibLehmerZeta fibLehmerEta (c₁ := 1) (c₂ := -1) 12
  rw [neg_neg, h12] at h
  exact h

end LowIndexAndLucasBridge

end PaperLib.NumberTheory.LucasLehmer
