/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeDegree

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coprime Congruence Lifting and Product-Coset Bijection for Genus-$2$ Hecke Operators

Establishes the distinct-prime ($p \ne q$, $p, q \nmid N$) double-coset arithmetic for
$\Gamma_0^{(2)}(N)$:
* Exact stabilizer intersection $\Gamma_{g_2 g_1} = \Gamma_{g_1} \cap \Gamma_{g_2}$ for
  $g_1 \in \{T(p), T_1(p^2)\}$ and $g_2 \in \{T(q), T_1(q^2)\}$.
* Explicit elementary Whitehead lifting inside $\Gamma_0^{(2)}(N)$ to congruence representatives
  $b \equiv I_4 \pmod{p^2}$ matching every right coset of $g_2$ modulo $q^2$.
* Exact product-coset bijection
  $(\Gamma \⧸ \Gamma_{g_1}) \times (\Gamma \⧸ \Gamma_{g_2}) \simeq
    \Gamma \⧸ \Gamma_{g_2 g_1}$ realizing $(g_2 b^{-1})(g_1 a^{-1}) = (g_2 g_1) h^{-1}$.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, Chapters 3--4.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 3.
-/

public section

noncomputable section

open Matrix Subgroup
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeDegree
open scoped BigOperators MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoprime

/-! ### 1. Coprime Stabilizer Intersection and Elementary Congruence Lifting -/

section CoprimeCosetLift

private lemma rat_int_of_coprime_mul {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b) (hcop : Nat.Coprime a b)
    (x : ℚ) (hax : ∃ m : ℤ, (a : ℚ) * x = (m : ℚ))
    (hbx : ∃ n : ℤ, (b : ℚ) * x = (n : ℚ)) : ∃ z : ℤ, x = (z : ℚ) := by
  obtain ⟨m, hm⟩ := hax
  obtain ⟨n, hn⟩ := hbx
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hbezQ : (1 : ℚ) = (a : ℚ) * (Nat.gcdA a b : ℚ) + (b : ℚ) * (Nat.gcdB a b : ℚ) := by
    exact_mod_cast hbez
  refine ⟨m * Nat.gcdA a b + n * Nat.gcdB a b, ?_⟩
  push_cast
  have h1 : x = ((a : ℚ) * x) * (Nat.gcdA a b : ℚ) + ((b : ℚ) * x) * (Nat.gcdB a b : ℚ) := by
    linear_combination x * hbezQ
  rw [hm, hn] at h1
  exact h1

private lemma int_dvd_of_coprime_mul {a N : ℕ} (hcop : Nat.Coprime a N) {z : ℤ}
    (h : (N : ℤ) ∣ (a : ℤ) * z) : (N : ℤ) ∣ z := by
  have hbez := Nat.gcd_eq_gcd_ab a N
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  obtain ⟨k, hk⟩ := h
  refine ⟨k * Nat.gcdA a N + z * Nat.gcdB a N, ?_⟩
  linear_combination z * hbez + Nat.gcdA a N * hk

private lemma heckeDiag_mul_comm_of_diag (d₁ d₂ e₁ e₂ d₁' d₂' e₁' e₂' : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hd₁' : 0 < d₁') (hd₂' : 0 < d₂') (he₁' : 0 < e₁') (he₂' : 0 < e₂')
    (h1 : d₁ * e₁ = d₂ * e₂) (h2 : d₁' * e₁' = d₂' * e₂') :
    heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ h1 *
        heckeDiag d₁' d₂' e₁' e₂' hd₁' hd₂' he₁' he₂' h2 =
      heckeDiag d₁' d₂' e₁' e₂' hd₁' hd₂' he₁' he₂' h2 *
        heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ h1 := by
  apply Subtype.ext
  change Matrix.fromBlocks _ 0 0 _ * Matrix.fromBlocks _ 0 0 _ =
    Matrix.fromBlocks _ 0 0 _ * Matrix.fromBlocks _ 0 0 _
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [mul_comm])

/-- Diagonal Hecke generators $g_1 \in \{T(p), T_1(p^2)\}$ and $g_2 \in \{T(q), T_1(q^2)\}$
commute in $\mathrm{GSp}_4^+(\mathbb{Q})$. -/
theorem heckeDiag_comm (p q : ℕ) (hp : 0 < p) (hq : 0 < q) {g₁ g₂ : GSp4Pos ℚ}
    (hg₁ : g₁ = petDiagT p hp ∨ g₁ = petDiagT1 p hp)
    (hg₂ : g₂ = petDiagT q hq ∨ g₂ = petDiagT1 q hq) :
    g₁ * g₂ = g₂ * g₁ := by
  rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl <;>
    exact heckeDiag_mul_comm_of_diag _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma heckeGen_int_and_inv_scaled {p : ℕ} (hp : 0 < p) {g : GSp4Pos ℚ}
    (hg : g = petDiagT p hp ∨ g = petDiagT1 p hp) :
    (∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ, g.1 = M.map (Int.castRingHom ℚ)) ∧
    (∃ N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
      ((p ^ 2 : ℕ) : ℚ) • g⁻¹.1 = N.map (Int.castRingHom ℚ)) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rcases hg with rfl | rfl
  · refine ⟨⟨Matrix.fromBlocks (Matrix.diagonal ![(1 : ℤ), 1]) 0 0
        (Matrix.diagonal ![(p : ℤ), p]), by
        rw [Matrix.fromBlocks_map]
        ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
          simp [heckeDiagT_val]⟩,
      ⟨Matrix.fromBlocks (Matrix.diagonal ![(p ^ 2 : ℤ), p ^ 2]) 0 0
        (Matrix.diagonal ![(p : ℤ), p]), ?_⟩⟩
    rw [gsp4Pos_inv_val, heckeDiagT_similitude, smul_smul, heckeDiagT_val,
      sympInvMat_fromBlocks, Matrix.fromBlocks_map]
    ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp <;> field_simp [hpQ]
  · refine ⟨⟨Matrix.fromBlocks (Matrix.diagonal ![(1 : ℤ), p]) 0 0
        (Matrix.diagonal ![(p ^ 2 : ℤ), p]), by
        rw [Matrix.fromBlocks_map]
        ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
          simp [heckeDiagT1_val]⟩,
      ⟨Matrix.fromBlocks (Matrix.diagonal ![(p ^ 2 : ℤ), p]) 0 0
        (Matrix.diagonal ![(1 : ℤ), p]), ?_⟩⟩
    rw [gsp4Pos_inv_val, heckeDiagT1_similitude, smul_smul, heckeDiagT1_val,
      sympInvMat_fromBlocks, Matrix.fromBlocks_map]
    ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp <;> field_simp [hpQ]

private lemma conj_scaled_int_and_dvdN {N p : ℕ} (hp : 0 < p) {g : GSp4Pos ℚ}
    (hg : g = petDiagT p hp ∨ g = petDiagT1 p hp)
    {x : GSp4Pos ℚ} (hx : x ∈ gamma0SiegelRat N) :
    (∀ r s, ∃ m : ℤ, ((p ^ 2 : ℕ) : ℚ) * (g * x * g⁻¹).1 r s = (m : ℚ)) ∧
    (∀ r s, ∃ m : ℤ, ((p ^ 2 : ℕ) : ℚ) * (g⁻¹ * x * g).1 r s = (m : ℚ)) ∧
    (∀ r s : Fin 2, ∃ m : ℤ,
      ((p ^ 2 : ℕ) : ℚ) * (g * x * g⁻¹).1 (Sum.inr r) (Sum.inl s) = ((N : ℤ) * m : ℚ)) ∧
    (∀ r s : Fin 2, ∃ m : ℤ,
      ((p ^ 2 : ℕ) : ℚ) * (g⁻¹ * x * g).1 (Sum.inr r) (Sum.inl s) = ((N : ℤ) * m : ℚ)) := by
  obtain ⟨u, huN, rfl⟩ := hx
  obtain ⟨Mg, hMg⟩ := (heckeGen_int_and_inv_scaled hp hg).1
  obtain ⟨Ng, hNg⟩ := (heckeGen_int_and_inv_scaled hp hg).2
  have huQ : (sp4IntToGSp4Pos ℚ u).1 = u.1.map (Int.castRingHom ℚ) := rfl
  have h1 : ((p ^ 2 : ℕ) : ℚ) • (g * sp4IntToGSp4Pos ℚ u * g⁻¹).1 =
      (Mg * u.1 * Ng).map (Int.castRingHom ℚ) := by
    rw [gsp4Pos_mul_val, gsp4Pos_mul_val, ← Matrix.mul_smul,
      hMg, hNg, huQ, ← Matrix.map_mul, ← Matrix.map_mul]
  have h2 : ((p ^ 2 : ℕ) : ℚ) • (g⁻¹ * sp4IntToGSp4Pos ℚ u * g).1 =
      (Ng * u.1 * Mg).map (Int.castRingHom ℚ) := by
    rw [gsp4Pos_mul_val, gsp4Pos_mul_val, ← Matrix.smul_mul, ← Matrix.smul_mul,
      hMg, hNg, huQ, ← Matrix.map_mul, ← Matrix.map_mul]
  have hMg21 : ∀ i j : Fin 2, Mg (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j
    have heq := congrArg (fun M : Matrix _ _ ℚ ↦ M (Sum.inr i) (Sum.inl j)) hMg
    rcases hg with rfl | rfl <;>
      simp only [heckeDiagT_val, heckeDiagT1_val, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, Matrix.map_apply, Int.coe_castRingHom] at heq <;>
      exact_mod_cast heq.symm
  have hNg21 : ∀ i j : Fin 2, Ng (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j
    have heq := congrArg (fun M : Matrix _ _ ℚ ↦ M (Sum.inr i) (Sum.inl j)) hNg
    have hgi : g⁻¹.1 (Sum.inr i) (Sum.inl j) = 0 := by
      rw [gsp4Pos_inv_val, Matrix.smul_apply, smul_eq_mul]
      rcases hg with rfl | rfl
      · rw [heckeDiagT_val, sympInvMat_fromBlocks]; simp
      · rw [heckeDiagT1_val, sympInvMat_fromBlocks]; simp
    simp only [Matrix.smul_apply, smul_eq_mul, hgi, mul_zero, Matrix.map_apply,
      Int.coe_castRingHom] at heq
    exact_mod_cast heq.symm
  have h1diag : ∀ r s : Fin 2, (N : ℤ) ∣ (Mg * u.1 * Ng) (Sum.inr r) (Sum.inl s) := by
    intro r s
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      refine dvd_add ?_ ?_
      · refine Finset.dvd_sum fun l _ ↦ by rw [hMg21 r l, zero_mul]; exact dvd_zero _
      · refine Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (huN l k) _
    · refine Finset.dvd_sum fun k _ ↦ by rw [hNg21 k s, mul_zero]; exact dvd_zero _
  have h2diag : ∀ r s : Fin 2, (N : ℤ) ∣ (Ng * u.1 * Mg) (Sum.inr r) (Sum.inl s) := by
    intro r s
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      refine dvd_add ?_ ?_
      · refine Finset.dvd_sum fun l _ ↦ by rw [hNg21 r l, zero_mul]; exact dvd_zero _
      · refine Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (huN l k) _
    · refine Finset.dvd_sum fun k _ ↦ by rw [hMg21 k s, mul_zero]; exact dvd_zero _
  refine ⟨fun r s ↦ ⟨(Mg * u.1 * Ng) r s, ?_⟩, fun r s ↦ ⟨(Ng * u.1 * Mg) r s, ?_⟩,
    fun r s ↦ ?_, fun r s ↦ ?_⟩
  · simpa using congrArg (fun M : Matrix _ _ ℚ ↦ M r s) h1
  · simpa using congrArg (fun M : Matrix _ _ ℚ ↦ M r s) h2
  · obtain ⟨k, hk⟩ := h1diag r s
    refine ⟨k, ?_⟩
    have := congrArg (fun M : Matrix _ _ ℚ ↦ M (Sum.inr r) (Sum.inl s)) h1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom, hk] at this
    simpa using this
  · obtain ⟨k, hk⟩ := h2diag r s
    refine ⟨k, ?_⟩
    have := congrArg (fun M : Matrix _ _ ℚ ↦ M (Sum.inr r) (Sum.inl s)) h2
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom, hk] at this
    simpa using this

private lemma mem_gamma0SiegelRat_of_coprime_conj {N p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p ≠ q) (hqN : ¬ q ∣ N) {g₁ g₂ w : GSp4Pos ℚ}
    (hg₁ : g₁ = petDiagT p hp.pos ∨ g₁ = petDiagT1 p hp.pos)
    (hg₂ : g₂ = petDiagT q hq.pos ∨ g₂ = petDiagT1 q hq.pos)
    (hw1 : ∃ x₁ ∈ gamma0SiegelRat N, w = g₁ * x₁ * g₁⁻¹)
    (hw2 : ∃ x₂ ∈ gamma0SiegelRat N, w = g₂⁻¹ * x₂ * g₂) :
    w ∈ gamma0SiegelRat N := by
  obtain ⟨x₁, hx₁, hw1eq⟩ := hw1
  obtain ⟨x₂, hx₂, hw2eq⟩ := hw2
  have hcop_pq : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm).pow_left 2
      |>.pow_right 2)
  have hcop_qN : Nat.Coprime (q ^ 2) N := (hq.coprime_iff_not_dvd.mpr hqN).pow_left 2
  have h1 := (conj_scaled_int_and_dvdN hp.pos hg₁ hx₁).1
  have h2 := (conj_scaled_int_and_dvdN hq.pos hg₂ hx₂).2.1
  have h2N := (conj_scaled_int_and_dvdN hq.pos hg₂ hx₂).2.2.2
  have hent : ∀ r s, ∃ z : ℤ, w.1 r s = (z : ℚ) := fun r s ↦
    rat_int_of_coprime_mul (pow_pos hp.pos 2) (pow_pos hq.pos 2) hcop_pq (w.1 r s)
      (by rw [hw1eq]; exact h1 r s) (by rw [hw2eq]; exact h2 r s)
  choose WZ hWZ using hent
  have hsim1 : gspSimilitude w.1 = 1 := by
    rw [hw1eq]
    obtain ⟨u, _, rfl⟩ := hx₁
    have h1u : gspSimilitude (sp4IntToGSp4Pos ℚ u).1 = 1 := gspSimilitude_sp4Int_rat u
    have hg1inv : gspSimilitude (g₁ * g₁⁻¹).1 = 1 := by
      rw [mul_inv_cancel]; exact gspSimilitude_one
    rw [gspSimilitude_mul, gspSimilitude_mul, h1u, mul_one]
    rwa [gspSimilitude_mul] at hg1inv
  refine mem_gamma0SiegelRat_of_intMat hsim1 (Matrix.of WZ) (by ext r s; exact hWZ r s) ?_
  intro r s
  obtain ⟨m, hm⟩ := h2N r s
  rw [← hw2eq, hWZ (Sum.inr r) (Sum.inl s)] at hm
  have hz : (q ^ 2 : ℤ) * WZ (Sum.inr r) (Sum.inl s) = (N : ℤ) * m := by
    exact_mod_cast hm
  exact int_dvd_of_coprime_mul hcop_qN ⟨m, hz⟩

/-- Exact stabilizer intersection for coprime good primes $p \ne q$:
$\Gamma_{g_2 g_1} = \Gamma_{g_1} \cap \Gamma_{g_2}$ for $g_1 \in \{T(p), T_1(p^2)\}$ and
$g_2 \in \{T(q), T_1(q^2)\}$. -/
theorem gammaConjInterRat_mul_eq_inf (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) {g₁ g₂ : GSp4Pos ℚ}
    (hg₁ : g₁ = petDiagT p hp.pos ∨ g₁ = petDiagT1 p hp.pos)
    (hg₂ : g₂ = petDiagT q hq.pos ∨ g₂ = petDiagT1 q hq.pos) :
    gammaConjInterRat N (g₂ * g₁) = gammaConjInterRat N g₁ ⊓ gammaConjInterRat N g₂ := by
  ext x
  simp only [Subgroup.mem_inf, mem_gammaConjInterRat_iff]
  constructor
  · rintro ⟨hx, hgx⟩
    have h1 : g₁ * x * g₁⁻¹ ∈ gamma0SiegelRat N :=
      mem_gamma0SiegelRat_of_coprime_conj hp hq hpq hqN hg₁ hg₂
        ⟨x, hx, rfl⟩ ⟨g₂ * g₁ * x * (g₂ * g₁)⁻¹, hgx, by group⟩
    have h2 : g₂ * x * g₂⁻¹ ∈ gamma0SiegelRat N := by
      have hcomm := heckeDiag_comm p q hp.pos hq.pos hg₁ hg₂
      refine mem_gamma0SiegelRat_of_coprime_conj hq hp hpq.symm hpN hg₂ hg₁
        ⟨x, hx, rfl⟩ ⟨g₂ * g₁ * x * (g₂ * g₁)⁻¹, hgx, ?_⟩
      rw [← hcomm]; group
    exact ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩
  · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hx, ?_⟩
    have hcop_pq : Nat.Coprime (p ^ 2) (q ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm).pow_left 2
        |>.pow_right 2)
    have hcop_qN : Nat.Coprime (q ^ 2) N := (hq.coprime_iff_not_dvd.mpr hqN).pow_left 2
    have hcomm := heckeDiag_comm p q hp.pos hq.pos hg₁ hg₂
    have heq1 : (g₂ * g₁) * x * (g₂ * g₁)⁻¹ = g₂ * (g₁ * x * g₁⁻¹) * g₂⁻¹ := by group
    have heq2 : (g₂ * g₁) * x * (g₂ * g₁)⁻¹ = g₁ * (g₂ * x * g₂⁻¹) * g₁⁻¹ := by
      rw [← hcomm]; group
    have hsc1 := (conj_scaled_int_and_dvdN hp.pos hg₁ h2).1
    have hsc2 := (conj_scaled_int_and_dvdN hq.pos hg₂ h1).1
    have hsc2N := (conj_scaled_int_and_dvdN hq.pos hg₂ h1).2.2.1
    have hent : ∀ r s, ∃ z : ℤ, ((g₂ * g₁) * x * (g₂ * g₁)⁻¹).1 r s = (z : ℚ) := fun r s ↦
      rat_int_of_coprime_mul (pow_pos hp.pos 2) (pow_pos hq.pos 2) hcop_pq _
        (by rw [heq2]; exact hsc1 r s) (by rw [heq1]; exact hsc2 r s)
    choose WZ hWZ using hent
    have hsim1 : gspSimilitude ((g₂ * g₁) * x * (g₂ * g₁)⁻¹).1 = 1 := by
      rw [heq1]
      obtain ⟨u, _, hu⟩ := h1
      rw [← hu]
      have h1u : gspSimilitude (sp4IntToGSp4Pos ℚ u).1 = 1 := gspSimilitude_sp4Int_rat u
      have hg2inv : gspSimilitude (g₂ * g₂⁻¹).1 = 1 := by
        rw [mul_inv_cancel]; exact gspSimilitude_one
      rw [gspSimilitude_mul, gspSimilitude_mul, h1u, mul_one]
      rwa [gspSimilitude_mul] at hg2inv
    refine mem_gamma0SiegelRat_of_intMat hsim1 (Matrix.of WZ) (by ext r s; exact hWZ r s) ?_
    intro r s
    obtain ⟨m, hm⟩ := hsc2N r s
    rw [← heq1, hWZ (Sum.inr r) (Sum.inl s)] at hm
    have hz : (q ^ 2 : ℤ) * WZ (Sum.inr r) (Sum.inl s) = (N : ℤ) * m := by
      exact_mod_cast hm
    exact int_dvd_of_coprime_mul hcop_qN ⟨m, hz⟩

private lemma conj_mem_gamma0_of_congr_one {N p : ℕ} (hp : Nat.Prime p) (hpN : ¬ p ∣ N)
    {g : GSp4Pos ℚ} (hg : g = petDiagT p hp.pos ∨ g = petDiagT1 p hp.pos)
    (b : Gamma0Siegel N) (hb : b.1.1.map (Int.castRingHom (ZMod (p ^ 2))) = 1) :
    g * sp4IntToGSp4Pos ℚ b.1 * g⁻¹ ∈ gamma0SiegelRat N ∧
    g⁻¹ * sp4IntToGSp4Pos ℚ b.1 * g ∈ gamma0SiegelRat N := by
  have hXex : ∀ r s, ∃ x : ℤ, b.1.1 r s - (1 : Matrix _ _ ℤ) r s = ((p ^ 2 : ℕ) : ℤ) * x :=
    fun r s ↦ by
      have hij := congrArg (fun M : Matrix _ _ (ZMod (p ^ 2)) ↦ M r s) hb
      have hsub : ((b.1.1 r s - (1 : Matrix _ _ ℤ) r s : ℤ) : ZMod (p ^ 2)) = 0 := by
        rw [Int.cast_sub]
        have h1 : ((b.1.1 r s : ℤ) : ZMod (p ^ 2)) = (1 : Matrix _ _ (ZMod (p ^ 2))) r s := hij
        rw [h1]; by_cases h : r = s <;> simp [Matrix.one_apply, h]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hsub
  choose XZ' hXZ using hXex
  let XZ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := Matrix.of XZ'
  have hbX : b.1.1 = 1 + ((p ^ 2 : ℕ) : ℤ) • XZ := by
    ext r s; simp [XZ, sub_eq_iff_eq_add.mp (hXZ r s), add_comm]
  obtain ⟨Mg, hMg⟩ := (heckeGen_int_and_inv_scaled hp.pos hg).1
  obtain ⟨Ng, hNg⟩ := (heckeGen_int_and_inv_scaled hp.pos hg).2
  have hcop : Nat.Coprime (p ^ 2) N := (hp.coprime_iff_not_dvd.mpr hpN).pow_left 2
  have hgg : g.1 * g⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hgg' : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hbQ : (sp4IntToGSp4Pos ℚ b.1).1 = 1 + ((p ^ 2 : ℕ) : ℚ) • XZ.map (Int.castRingHom ℚ) := by
    change b.1.1.map (Int.castRingHom ℚ) = _
    rw [hbX]; ext r s
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    by_cases h : r = s <;> simp [Matrix.one_apply, h]
  have hmem_b : sp4IntToGSp4Pos ℚ b.1 ∈ gamma0SiegelRat N := ⟨b.1, b.2, rfl⟩
  have hsc := conj_scaled_int_and_dvdN hp.pos hg hmem_b
  constructor
  · let W1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := 1 + Mg * XZ * Ng
    have hsim1 : gspSimilitude (g * sp4IntToGSp4Pos ℚ b.1 * g⁻¹).1 = 1 := by
      have h1b : gspSimilitude (sp4IntToGSp4Pos ℚ b.1).1 = 1 := gspSimilitude_sp4Int_rat b.1
      have hg1 : gspSimilitude (g * g⁻¹).1 = 1 := by rw [mul_inv_cancel]; exact gspSimilitude_one
      rw [gspSimilitude_mul, gspSimilitude_mul, h1b, mul_one]; rwa [gspSimilitude_mul] at hg1
    have hW1eq : (g * sp4IntToGSp4Pos ℚ b.1 * g⁻¹).1 = W1.map (Int.castRingHom ℚ) := by
      rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hbQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        hgg, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_smul, hMg, hNg,
        ← Matrix.map_mul, ← Matrix.map_mul]
      ext r s
      simp only [W1, Matrix.map_apply, Matrix.add_apply, Int.coe_castRingHom, Int.cast_add]
      by_cases h : r = s <;> simp [Matrix.one_apply, h]
    refine mem_gamma0SiegelRat_of_intMat hsim1 W1 hW1eq fun r s ↦ ?_
    obtain ⟨m, hm⟩ := hsc.2.2.1 r s
    rw [hW1eq] at hm
    have hz : ((p ^ 2 : ℕ) : ℤ) * W1 (Sum.inr r) (Sum.inl s) = (N : ℤ) * m := by
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hm
      exact_mod_cast hm
    exact int_dvd_of_coprime_mul hcop ⟨m, hz⟩
  · let W2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := 1 + Ng * XZ * Mg
    have hsim1 : gspSimilitude (g⁻¹ * sp4IntToGSp4Pos ℚ b.1 * g).1 = 1 := by
      have h1b : gspSimilitude (sp4IntToGSp4Pos ℚ b.1).1 = 1 := gspSimilitude_sp4Int_rat b.1
      have hg1 : gspSimilitude (g⁻¹ * g).1 = 1 := by rw [inv_mul_cancel]; exact gspSimilitude_one
      rw [gspSimilitude_mul, gspSimilitude_mul, h1b, mul_one]; rwa [gspSimilitude_mul] at hg1
    have hW2eq : (g⁻¹ * sp4IntToGSp4Pos ℚ b.1 * g).1 = W2.map (Int.castRingHom ℚ) := by
      rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hbQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        hgg', Matrix.mul_smul, Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.smul_mul, hMg, hNg,
        ← Matrix.map_mul, ← Matrix.map_mul]
      ext r s
      simp only [W2, Matrix.map_apply, Matrix.add_apply, Int.coe_castRingHom, Int.cast_add]
      by_cases h : r = s <;> simp [Matrix.one_apply, h]
    refine mem_gamma0SiegelRat_of_intMat hsim1 W2 hW2eq fun r s ↦ ?_
    obtain ⟨m, hm⟩ := hsc.2.2.2 r s
    rw [hW2eq] at hm
    have hz : ((p ^ 2 : ℕ) : ℤ) * W2 (Sum.inr r) (Sum.inl s) = (N : ℤ) * m := by
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hm
      exact_mod_cast hm
    exact int_dvd_of_coprime_mul hcop ⟨m, hz⟩

/-- Subgroup of `Gamma0Siegel N` consisting of elements admitting a lift in `Gamma0Siegel N`
congruent to themselves modulo $q^2$ and to $I_4$ modulo $p^2$. -/
@[expose]
def congrLiftSubgroup (N p q : ℕ) : Subgroup (Gamma0Siegel N) where
  carrier := { u | ∃ b : Gamma0Siegel N,
    b.1.1.map (Int.castRingHom (ZMod (q ^ 2))) = u.1.1.map (Int.castRingHom (ZMod (q ^ 2))) ∧
    b.1.1.map (Int.castRingHom (ZMod (p ^ 2))) = 1 }
  one_mem' := ⟨1, rfl, by ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]⟩
  mul_mem' := by
    rintro u₁ u₂ ⟨b₁, hq₁, hp₁⟩ ⟨b₂, hq₂, hp₂⟩
    refine ⟨b₁ * b₂, ?_, ?_⟩
    · change (b₁.1.1 * b₂.1.1).map _ = (u₁.1.1 * u₂.1.1).map _
      rw [Matrix.map_mul, Matrix.map_mul, hq₁, hq₂]
    · change (b₁.1.1 * b₂.1.1).map _ = 1
      rw [Matrix.map_mul, hp₁, hp₂, Matrix.mul_one]
  inv_mem' := by
    rintro u ⟨b, hq, hp⟩
    refine ⟨b⁻¹, ?_, ?_⟩
    · have hbi : (b⁻¹.1.1 * b.1.1).map (Int.castRingHom (ZMod (q ^ 2))) = 1 := by
        have h1 : b⁻¹.1.1 * b.1.1 = 1 := congrArg Subtype.val (inv_mul_cancel b.1)
        rw [h1]; ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
      have hui : (u.1.1 * u⁻¹.1.1).map (Int.castRingHom (ZMod (q ^ 2))) = 1 := by
        have h1 : u.1.1 * u⁻¹.1.1 = 1 := congrArg Subtype.val (mul_inv_cancel u.1)
        rw [h1]; ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
      calc
        b⁻¹.1.1.map (Int.castRingHom (ZMod (q ^ 2)))
            = b⁻¹.1.1.map (Int.castRingHom (ZMod (q ^ 2))) * 1 := (Matrix.mul_one _).symm
        _ = b⁻¹.1.1.map (Int.castRingHom (ZMod (q ^ 2))) *
              (u.1.1.map (Int.castRingHom (ZMod (q ^ 2))) *
                u⁻¹.1.1.map (Int.castRingHom (ZMod (q ^ 2)))) := by
              rw [← Matrix.map_mul, hui]
        _ = (b⁻¹.1.1.map (Int.castRingHom (ZMod (q ^ 2))) *
              b.1.1.map (Int.castRingHom (ZMod (q ^ 2)))) *
              u⁻¹.1.1.map (Int.castRingHom (ZMod (q ^ 2))) := by
              rw [← hq, Matrix.mul_assoc]
        _ = u⁻¹.1.1.map (Int.castRingHom (ZMod (q ^ 2))) := by
              rw [← Matrix.map_mul, hbi, Matrix.one_mul]
    · have hbi : (b⁻¹.1.1 * b.1.1).map (Int.castRingHom (ZMod (p ^ 2))) = 1 := by
        have h1 : b⁻¹.1.1 * b.1.1 = 1 := congrArg Subtype.val (inv_mul_cancel b.1)
        rw [h1]; ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
      rw [Matrix.map_mul, hp, Matrix.mul_one] at hbi
      exact hbi

private lemma exists_crt_multiplier (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    ∃ m : ℤ, (m : ZMod (q ^ 2)) = 1 ∧ (m : ZMod (p ^ 2)) = 0 := by
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm).pow_left 2
      |>.pow_right 2)
  let m : ℤ := ((p ^ 2 : ℕ) : ℤ) * Nat.gcdA (p ^ 2) (q ^ 2)
  refine ⟨m, ?_, ?_⟩
  · have hbez := Nat.gcd_eq_gcd_ab (p ^ 2) (q ^ 2)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hz : ((m - 1 : ℤ) : ZMod (q ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mpr
        ⟨-Nat.gcdB (p ^ 2) (q ^ 2), by dsimp only [m]; linarith⟩
    simpa [sub_eq_zero] using hz
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr ⟨Nat.gcdA (p ^ 2) (q ^ 2), rfl⟩

private lemma gamma0Upper_mem_congrLift {N p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (S : Matrix (Fin 2) (Fin 2) ℤ) (hS : Sᵀ = S) :
    gamma0Upper N S hS ∈ congrLiftSubgroup N p q := by
  obtain ⟨m, hmq, hmp⟩ := exists_crt_multiplier p q hp hq hpq
  refine ⟨gamma0Upper N (Matrix.of fun i j ↦ m * S i j)
      (by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        have hji : S j i = S i j := congrArg (fun M : Matrix _ _ ℤ ↦ M i j) hS
        rw [hji]), ?_, ?_⟩
  · ext r s; rcases r with r | r <;> rcases s with s | s <;>
      simp [gamma0Upper_val, hmq]
  · ext r s; rcases r with r | r <;> rcases s with s | s <;>
      simp [gamma0Upper_val, hmp, Matrix.one_apply]

private lemma gamma0Levi_upperShear_mem_congrLift {N p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (a : ℤ) :
    gamma0Levi N !![1, 0; -a, 1] !![1, a; 0, 1]
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]) ∈
      congrLiftSubgroup N p q := by
  obtain ⟨m, hmq, hmp⟩ := exists_crt_multiplier p q hp hq hpq
  refine ⟨gamma0Levi N !![1, 0; -(m * a), 1] !![1, m * a; 0, 1]
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]), ?_, ?_⟩
  · ext r s; rcases r with r | r <;> rcases s with s | s <;>
      fin_cases r <;> fin_cases s <;> simp [gamma0Levi_val, hmq]
  · ext r s; rcases r with r | r <;> rcases s with s | s <;>
      fin_cases r <;> fin_cases s <;> simp [gamma0Levi_val, hmp]

private lemma gamma0Levi_lowerShear_mem_congrLift {N p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (a : ℤ) :
    gamma0Levi N !![1, -a; 0, 1] !![1, 0; a, 1]
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]) ∈
      congrLiftSubgroup N p q := by
  obtain ⟨m, hmq, hmp⟩ := exists_crt_multiplier p q hp hq hpq
  refine ⟨gamma0Levi N !![1, -(m * a); 0, 1] !![1, 0; m * a, 1]
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply]), ?_, ?_⟩
  · ext r s; rcases r with r | r <;> rcases s with s | s <;>
      fin_cases r <;> fin_cases s <;> simp [gamma0Levi_val, hmq]
  · ext r s; rcases r with r | r <;> rcases s with s | s <;>
      fin_cases r <;> fin_cases s <;> simp [gamma0Levi_val, hmp]

private lemma gamma0Embed0_unip_mem_congrLift {N p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (t : ℤ) :
    gamma0Embed0 N 1 t 0 1 (by ring) ∈ congrLiftSubgroup N p q ∧
    gamma0Embed0 N 1 0 t 1 (by ring) ∈ congrLiftSubgroup N p q := by
  obtain ⟨m, hmq, hmp⟩ := exists_crt_multiplier p q hp hq hpq
  constructor
  · refine ⟨gamma0Embed0 N 1 (m * t) 0 1 (by ring), ?_, ?_⟩
    · ext r s; rcases r with r | r <;> rcases s with s | s <;>
        fin_cases r <;> fin_cases s <;> simp [gamma0Embed0_val, hmq]
    · ext r s; rcases r with r | r <;> rcases s with s | s <;>
        fin_cases r <;> fin_cases s <;> simp [gamma0Embed0_val, hmp]
  · refine ⟨gamma0Embed0 N 1 0 (m * t) 1 (by ring), ?_, ?_⟩
    · ext r s; rcases r with r | r <;> rcases s with s | s <;>
        fin_cases r <;> fin_cases s <;> simp [gamma0Embed0_val, hmq]
    · ext r s; rcases r with r | r <;> rcases s with s | s <;>
        fin_cases r <;> fin_cases s <;> simp [gamma0Embed0_val, hmp]

private lemma gamma0Embed0_mul (N : ℕ) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ)
    (h₁ : a₁ * d₁ - (N : ℤ) * c₁ * b₁ = 1) (h₂ : a₂ * d₂ - (N : ℤ) * c₂ * b₂ = 1) :
    gamma0Embed0 N a₁ b₁ c₁ d₁ h₁ * gamma0Embed0 N a₂ b₂ c₂ d₂ h₂ =
      gamma0Embed0 N (a₁ * a₂ + (N : ℤ) * b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) ((N : ℤ) * c₁ * b₂ + d₁ * d₂)
        (by linear_combination (a₂ * d₂ - (N : ℤ) * c₂ * b₂) * h₁ + h₂) := by
  apply Subtype.ext; apply Subtype.ext
  change Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _ = Matrix.fromBlocks _ _ _ _
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · ext r s; fin_cases r <;> fin_cases s <;> simp; ring
  · ext r s; fin_cases r <;> fin_cases s <;> simp
  · ext r s; fin_cases r <;> fin_cases s <;> simp; ring
  · ext r s; fin_cases r <;> fin_cases s <;> simp

private lemma gamma0Embed0_mem_congrLift_of_coprime {N p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p ≠ q) (hqN : ¬ q ∣ N)
    (a b c d : ℤ) (hdet : a * d - (N : ℤ) * c * b = 1) (hdq : ¬ (q : ℤ) ∣ d) :
    gamma0Embed0 N a b c d hdet ∈ congrLiftSubgroup N p q := by
  have hcopN : Nat.Coprime N (q ^ 2) := (hq.coprime_iff_not_dvd.mpr hqN).symm.pow_right 2
  have hcopd : Nat.Coprime d.natAbs (q ^ 2) := by
    have hqnd : ¬ q ∣ d.natAbs := fun hd ↦ hdq (Int.natCast_dvd.mpr hd)
    exact (hq.coprime_iff_not_dvd.mpr hqnd).symm.pow_right 2
  let k : ℤ := Nat.gcdA N (q ^ 2)
  have hNk : ((N : ℤ) * k : ZMod (q ^ 2)) = 1 := by
    have hbez := Nat.gcd_eq_gcd_ab N (q ^ 2)
    rw [hcopN.gcd_eq_one, Nat.cast_one] at hbez
    have hsub : (((N : ℤ) * k - 1 : ℤ) : ZMod (q ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mpr
        ⟨-Nat.gcdB N (q ^ 2), by dsimp only [k]; linarith⟩
    simpa [sub_eq_zero] using hsub
  let u₀ : ℤ := Nat.gcdA d.natAbs (q ^ 2)
  let u : ℤ := if 0 ≤ d then u₀ else -u₀
  have hud : (u * d : ZMod (q ^ 2)) = 1 := by
    have hbez := Nat.gcd_eq_gcd_ab d.natAbs (q ^ 2)
    rw [hcopd.gcd_eq_one, Nat.cast_one] at hbez
    have heq : u * d = (d.natAbs : ℤ) * u₀ := by
      by_cases h0 : 0 ≤ d
      · simp only [u, h0, ↓reduceIte, Int.natAbs_of_nonneg h0]; ring
      · simp only [u, h0, ↓reduceIte, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]; ring
    have hsub : ((u * d - 1 : ℤ) : ZMod (q ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mpr
        ⟨-Nat.gcdB d.natAbs (q ^ 2), by rw [heq]; dsimp only [u₀]; linarith⟩
    simpa [sub_eq_zero] using hsub
  have hU := fun t ↦ (gamma0Embed0_unip_mem_congrLift (N := N) hp hq hpq t).1
  have hL := fun t ↦ (gamma0Embed0_unip_mem_congrLift (N := N) hp hq hpq t).2
  let W : Gamma0Siegel N :=
    gamma0Embed0 N 1 (b * u) 0 1 (by ring) *
    (gamma0Embed0 N 1 u 0 1 (by ring) * gamma0Embed0 N 1 0 (-k * d) 1 (by ring) *
      gamma0Embed0 N 1 u 0 1 (by ring)) *
    (gamma0Embed0 N 1 (-1) 0 1 (by ring) * gamma0Embed0 N 1 0 k 1 (by ring) *
      gamma0Embed0 N 1 (-1) 0 1 (by ring)) *
    gamma0Embed0 N 1 0 (c * u) 1 (by ring)
  have hWmem : W ∈ congrLiftSubgroup N p q :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hU _)
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hU _) (hL _)) (hU _)))
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hU _) (hL _)) (hU _))) (hL _)
  obtain ⟨bW, hbq, hbp⟩ := hWmem
  refine ⟨bW, hbq.trans ?_, hbp⟩
  have hdetQ : (a : ZMod (q ^ 2)) * (d : ZMod (q ^ 2)) -
      (N : ZMod (q ^ 2)) * (c : ZMod (q ^ 2)) * (b : ZMod (q ^ 2)) = 1 := by
    have := congrArg (Int.castRingHom (ZMod (q ^ 2))) hdet
    simpa using this
  have hNk' : (N : ZMod (q ^ 2)) * (k : ZMod (q ^ 2)) = 1 := by exact_mod_cast hNk
  have hud' : (u : ZMod (q ^ 2)) * (d : ZMod (q ^ 2)) = 1 := by exact_mod_cast hud
  have hWred : W.1.1.map (Int.castRingHom (ZMod (q ^ 2))) =
      (gamma0Embed0 N a b c d hdet).1.1.map (Int.castRingHom (ZMod (q ^ 2))) := by
    have hE1 : (gamma0Embed0 N 1 u 0 1 (by ring) * gamma0Embed0 N 1 0 (-k * d) 1 (by ring) *
        gamma0Embed0 N 1 u 0 1 (by ring)).1.1.map (Int.castRingHom (ZMod (q ^ 2))) =
        (Matrix.fromBlocks !![(0 : ZMod (q ^ 2)), 0; 0, 1] !![(u : ZMod (q ^ 2)), 0; 0, 0]
          !![-(d : ZMod (q ^ 2)), 0; 0, 0] !![0, 0; 0, 1]) := by
      rw [gamma0Embed0_mul, gamma0Embed0_mul]
      simp only [gamma0Embed0_val, Matrix.fromBlocks_map]
      congr 1
      · ext r s; fin_cases r <;> fin_cases s
        · simp; linear_combination -(u : ZMod (q ^ 2)) * (d : ZMod (q ^ 2)) * hNk' - hud'
        · simp
        · simp
        · simp
      · ext r s; fin_cases r <;> fin_cases s
        · simp
          linear_combination -(u : ZMod (q ^ 2)) ^ 2 * (d : ZMod (q ^ 2)) * hNk' -
            (u : ZMod (q ^ 2)) * hud'
        · simp
        · simp
        · simp
      · ext r s; fin_cases r <;> fin_cases s
        · simp; linear_combination (d : ZMod (q ^ 2)) * hNk'
        · simp
        · simp
        · simp
      · ext r s; fin_cases r <;> fin_cases s
        · simp; linear_combination -(u : ZMod (q ^ 2)) * (d : ZMod (q ^ 2)) * hNk' - hud'
        · simp
        · simp
        · simp
    have hE2 : (gamma0Embed0 N 1 (-1) 0 1 (by ring) * gamma0Embed0 N 1 0 k 1 (by ring) *
        gamma0Embed0 N 1 (-1) 0 1 (by ring)).1.1.map (Int.castRingHom (ZMod (q ^ 2))) =
        (Matrix.fromBlocks !![(0 : ZMod (q ^ 2)), 0; 0, 1] !![(-1 : ZMod (q ^ 2)), 0; 0, 0]
          !![(1 : ZMod (q ^ 2)), 0; 0, 0] !![0, 0; 0, 1]) := by
      rw [gamma0Embed0_mul, gamma0Embed0_mul]
      simp only [gamma0Embed0_val, Matrix.fromBlocks_map]
      congr 1
      · ext r s; fin_cases r <;> fin_cases s
        · simp; linear_combination -hNk'
        · simp
        · simp
        · simp
      · ext r s; fin_cases r <;> fin_cases s
        · simp; linear_combination hNk'
        · simp
        · simp
        · simp
      · ext r s; fin_cases r <;> fin_cases s
        · simp; linear_combination hNk'
        · simp
        · simp
        · simp
      · ext r s; fin_cases r <;> fin_cases s
        · simp; linear_combination -hNk'
        · simp
        · simp
        · simp
    change (((gamma0Embed0 N 1 (b * u) 0 1 (by ring)).1.1 *
        (gamma0Embed0 N 1 u 0 1 (by ring) * gamma0Embed0 N 1 0 (-k * d) 1 (by ring) *
          gamma0Embed0 N 1 u 0 1 (by ring)).1.1) *
        (gamma0Embed0 N 1 (-1) 0 1 (by ring) * gamma0Embed0 N 1 0 k 1 (by ring) *
          gamma0Embed0 N 1 (-1) 0 1 (by ring)).1.1 *
        (gamma0Embed0 N 1 0 (c * u) 1 (by ring)).1.1).map (Int.castRingHom (ZMod (q ^ 2))) = _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hE1, hE2]
    simp only [gamma0Embed0_val, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1
    · ext r s; fin_cases r <;> fin_cases s
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -(u : ZMod (q ^ 2)) * hdetQ +
          ((a : ZMod (q ^ 2)) + (N : ZMod (q ^ 2)) * (b : ZMod (q ^ 2)) * (c : ZMod (q ^ 2)) *
            (u : ZMod (q ^ 2))) * hud'
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext r s; fin_cases r <;> fin_cases s
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (b : ZMod (q ^ 2)) * hud'
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext r s; fin_cases r <;> fin_cases s
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (N : ZMod (q ^ 2)) * (c : ZMod (q ^ 2)) * hud'
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact hWred

/-- Every $\mathrm{SL}_2$ embedding `gamma0Embed0 N a b c d` lies in `congrLiftSubgroup N p q`
for distinct primes $p \ne q$ with $q \nmid N$. -/
theorem gamma0Embed0_mem_congrLift {N p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) (a b c d : ℤ) (hdet : a * d - (N : ℤ) * c * b = 1) :
    gamma0Embed0 N a b c d hdet ∈ congrLiftSubgroup N p q := by
  by_cases hdq : ¬ (q : ℤ) ∣ d
  · exact gamma0Embed0_mem_congrLift_of_coprime hp hq hpq hqN a b c d hdet hdq
  · push Not at hdq
    have hnb : ¬ (q : ℤ) ∣ (N : ℤ) * b := fun hnb ↦ by
      have h1 : (q : ℤ) ∣ (1 : ℤ) := by
        have hdet' : a * d - (N : ℤ) * b * c = 1 := by linarith
        rw [← hdet']
        exact dvd_sub (dvd_mul_of_dvd_right hdq a) (dvd_mul_of_dvd_left hnb c)
      have := Int.le_of_dvd zero_lt_one h1; have := hq.one_lt; omega
    have hd' : ¬ (q : ℤ) ∣ (d + (N : ℤ) * b) := fun hsum ↦
      hnb ((dvd_add_right hdq).mp hsum)
    have hfacL : gamma0Embed0 N a b c d hdet =
        gamma0Embed0 N 1 0 (-1) 1 (by ring) *
          (gamma0Embed0 N 1 0 1 1 (by ring) * gamma0Embed0 N a b c d hdet) := by
      rw [← mul_assoc, gamma0Embed0_mul]
      apply Subtype.ext; apply Subtype.ext
      change _ = Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
      rw [Matrix.fromBlocks_multiply]
      ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [gamma0Embed0_val]
    rw [hfacL, gamma0Embed0_mul]
    refine Subgroup.mul_mem _ (gamma0Embed0_unip_mem_congrLift hp hq hpq (-1)).2 ?_
    exact gamma0Embed0_mem_congrLift_of_coprime hp hq hpq hqN _ _ _ _ _
      (by simpa [add_comm] using hd')

/-- `gamma0Swap N` lies in `congrLiftSubgroup N p q` for distinct primes $p \ne q$, $q \nmid N$. -/
theorem gamma0Swap_mem_congrLift {N p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (_hqN : ¬ q ∣ N) :
    gamma0Swap N ∈ congrLiftSubgroup N p q := by
  let s1 := gamma0Levi N !![1, 0; 1, 1] !![1, -1; 0, 1]
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
  let s2 := gamma0Levi N !![1, -1; 0, 1] !![1, 0; 1, 1]
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
  have hfac : gamma0Swap N = s1 * s2 * s1 := by
    apply Subtype.ext; apply Subtype.ext
    change Matrix.fromBlocks _ _ _ _ =
      Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
    simp only [Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp)
  rw [hfac]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (by simpa using gamma0Levi_upperShear_mem_congrLift (N := N) hp hq hpq (-1))
      (gamma0Levi_lowerShear_mem_congrLift (N := N) hp hq hpq 1))
      (by simpa using gamma0Levi_upperShear_mem_congrLift (N := N) hp hq hpq (-1))

/-- Every $\mathrm{SL}_2$ embedding `gamma0Embed1 N a b c d` lies in `congrLiftSubgroup N p q`
for distinct primes $p \ne q$ with $q \nmid N$. -/
theorem gamma0Embed1_mem_congrLift {N p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) (a b c d : ℤ) (hdet : a * d - (N : ℤ) * c * b = 1) :
    gamma0Embed1 N a b c d hdet ∈ congrLiftSubgroup N p q := by
  have hconj : gamma0Embed1 N a b c d hdet =
      gamma0Swap N * gamma0Embed0 N a b c d hdet * (gamma0Swap N)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext; apply Subtype.ext
    change Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _ =
      Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
    simp only [Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp)
  rw [hconj]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (gamma0Swap_mem_congrLift hp hq hpq hqN)
      (gamma0Embed0_mem_congrLift hp hq hpq hqN a b c d hdet))
    (Subgroup.inv_mem _ (gamma0Swap_mem_congrLift hp hq hpq hqN))

private lemma sympInv_mem_doubleCoset_congrLift (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) (d₁ d₂ e₁ e₂ : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hde : d₁ * e₁ = d₂ * e₂)
    (h1 : d₁ ∣ e₁) (h2 : d₂ ∣ e₂) (hcop : Nat.Coprime (e₁ * e₂) N) :
    ∃ γ₁ γ₂ : Gamma0Siegel N, γ₂ ∈ congrLiftSubgroup N p q ∧
      sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hde *
        sp4IntToGSp4Pos ℚ γ₂.1 = sympInv (heckeDiag d₁ d₂ e₁ e₂ hd₁ hd₂ he₁ he₂ hde) := by
  obtain ⟨q₁, hq₁⟩ := h1
  obtain ⟨q₂, hq₂⟩ := h2
  have hcop₁ : Nat.Coprime q₁ N :=
    Nat.Coprime.coprime_dvd_left (⟨d₁, by linarith⟩ : q₁ ∣ e₁) (Nat.Coprime.coprime_mul_right hcop)
  have hcop₂ : Nat.Coprime q₂ N :=
    Nat.Coprime.coprime_dvd_left (⟨d₂, by linarith⟩ : q₂ ∣ e₂) (Nat.Coprime.coprime_mul_left hcop)
  let x₁ : ℤ := Nat.gcdA q₁ N
  let y₁ : ℤ := -Nat.gcdB q₁ N
  let x₂ : ℤ := Nat.gcdA q₂ N
  let y₂ : ℤ := -Nat.gcdB q₂ N
  have hb₁ : (q₁ : ℤ) * x₁ - (N : ℤ) * y₁ = 1 := by
    have h := Nat.gcd_eq_gcd_ab q₁ N
    rw [hcop₁.gcd_eq_one, Nat.cast_one] at h; dsimp only [x₁, y₁]; linarith
  have hb₂ : (q₂ : ℤ) * x₂ - (N : ℤ) * y₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab q₂ N
    rw [hcop₂.gcd_eq_one, Nat.cast_one] at h; dsimp only [x₂, y₂]; linarith
  let γ₁ := gamma0Embed0 N (q₁ : ℤ) y₁ 1 x₁ (by linarith) *
    gamma0Embed1 N (q₂ : ℤ) y₂ 1 x₂ (by linarith)
  let γ₂ := gamma0Embed0 N ((q₁ : ℤ) * x₁) (-y₁) (-1) 1 (by linarith) *
    gamma0Embed1 N ((q₂ : ℤ) * x₂) (-y₂) (-1) 1 (by linarith)
  refine ⟨γ₁, γ₂, Subgroup.mul_mem _ (gamma0Embed0_mem_congrLift hp hq hpq hqN _ _ _ _ _)
    (gamma0Embed1_mem_congrLift hp hq hpq hqN _ _ _ _ _), ?_⟩
  rw [sympInv_heckeDiag]
  have hb₁Q : (q₁ : ℚ) * (x₁ : ℚ) - (N : ℚ) * (y₁ : ℚ) = 1 := by exact_mod_cast hb₁
  have hb₂Q : (q₂ : ℚ) * (x₂ : ℚ) - (N : ℚ) * (y₂ : ℚ) = 1 := by exact_mod_cast hb₂
  have he₁Q : (e₁ : ℚ) = (d₁ : ℚ) * (q₁ : ℚ) := by exact_mod_cast hq₁
  have he₂Q : (e₂ : ℚ) = (d₂ : ℚ) * (q₂ : ℚ) := by exact_mod_cast hq₂
  apply Subtype.ext
  simp only [γ₁, γ₂, Subgroup.coe_mul, map_mul, gsp4Pos_mul_val]
  change ((gamma0Embed0 N (q₁ : ℤ) y₁ 1 x₁ _).1.1.map (Int.castRingHom ℚ) *
      (gamma0Embed1 N (q₂ : ℤ) y₂ 1 x₂ _).1.1.map (Int.castRingHom ℚ) *
      Matrix.fromBlocks _ 0 0 _) *
      ((gamma0Embed0 N ((q₁ : ℤ) * x₁) (-y₁) (-1) 1 _).1.1.map (Int.castRingHom ℚ) *
        (gamma0Embed1 N ((q₂ : ℤ) * x₂) (-y₂) (-1) 1 _).1.1.map (Int.castRingHom ℚ)) =
    Matrix.fromBlocks _ 0 0 _
  simp only [gamma0Embed0_val, gamma0Embed1_val, Matrix.fromBlocks_map,
    Matrix.fromBlocks_multiply]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, he₁Q, he₂Q]
    · linear_combination (d₁ : ℚ) * (q₁ : ℚ) * hb₁Q
    · linear_combination (d₂ : ℚ) * (q₂ : ℚ) * hb₂Q
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, he₁Q, he₂Q] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, he₁Q, he₂Q] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, he₁Q, he₂Q]
    · linear_combination (d₁ : ℚ) * hb₁Q
    · linear_combination (d₂ : ℚ) * hb₂Q

private lemma tpCosetRep_m3_mem_congrLift (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) (a b : Fin q) :
    ∃ γ₁ γ₂ : Gamma0Siegel N, γ₂ ∈ congrLiftSubgroup N p q ∧
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT q hq.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        tpCosetRep q hq.pos (.m3 a b) := by
  have hcop : Nat.Coprime q N := hq.coprime_iff_not_dvd.mpr hqN
  let x : ℤ := Nat.gcdA q N
  let y : ℤ := -Nat.gcdB q N
  have hb : (q : ℤ) * x - (N : ℤ) * y = 1 := by
    have h := Nat.gcd_eq_gcd_ab q N
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; dsimp only [x, y]; linarith
  have hbQ : (q : ℚ) * (x : ℚ) - (N : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hb
  let g₁ := gamma0Embed0 N (q : ℤ) y 1 x (by linarith)
  let g₂ := gamma0Embed0 N ((q : ℤ) * x) (-y) (-1) 1 (by linarith)
  let u := gamma0Upper N !![0, 0; 0, (b.1 : ℤ)]
    (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
  let l := gamma0Levi N !![1, 0; -(a.1 : ℤ), 1] !![1, (a.1 : ℤ); 0, 1]
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
  refine ⟨g₁, g₂ * u * l, Subgroup.mul_mem _
    (Subgroup.mul_mem _ (gamma0Embed0_mem_congrLift hp hq hpq hqN _ _ _ _ _)
      (gamma0Upper_mem_congrLift hp hq hpq _ _))
    (gamma0Levi_upperShear_mem_congrLift hp hq hpq _), ?_⟩
  have hmid : sp4IntToGSp4Pos ℚ g₁.1 * petDiagT q hq.pos * sp4IntToGSp4Pos ℚ g₂.1 =
      heckeDiag q 1 1 q hq.pos one_pos one_pos hq.pos (by ring) := by
    apply Subtype.ext
    change g₁.1.1.map (Int.castRingHom ℚ) * (petDiagT q hq.pos).1 *
        g₂.1.1.map (Int.castRingHom ℚ) = _
    simp only [g₁, g₂, gamma0Embed0_val, heckeDiagT_val, heckeDiag_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1
    · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (q : ℚ) * hbQ
    · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination hbQ
  have hmul :
      sp4IntToGSp4Pos ℚ g₁.1 * petDiagT q hq.pos * sp4IntToGSp4Pos ℚ (g₂ * u * l).1 =
      heckeDiag q 1 1 q hq.pos one_pos one_pos hq.pos (by ring) *
        sp4IntToGSp4Pos ℚ u.1 * sp4IntToGSp4Pos ℚ l.1 := by
    simp only [Subgroup.coe_mul, map_mul, ← mul_assoc, hmid]
  rw [hmul]; apply Subtype.ext
  change (heckeDiag q 1 1 q hq.pos one_pos one_pos hq.pos (by ring)).1 *
      u.1.1.map (Int.castRingHom ℚ) * l.1.1.map (Int.castRingHom ℚ) = _
  simp only [u, l, gamma0Upper_val, gamma0Levi_val, heckeDiag_val, tpCosetRep_m3_val,
    Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
  congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma tpCosetRep_mem_congrLift (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) (i : TpCosetIndex q) :
    ∃ γ₁ γ₂ : Gamma0Siegel N, γ₂ ∈ congrLiftSubgroup N p q ∧
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT q hq.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        tpCosetRep q hq.pos i := by
  have hcop : Nat.Coprime q N := hq.coprime_iff_not_dvd.mpr hqN
  let x : ℤ := Nat.gcdA q N
  let y : ℤ := -Nat.gcdB q N
  have hb : (q : ℤ) * x - (N : ℤ) * y = 1 := by
    have h := Nat.gcd_eq_gcd_ab q N
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; dsimp only [x, y]; linarith
  have hbQ : (q : ℚ) * (x : ℚ) - (N : ℚ) * (y : ℚ) = 1 := by exact_mod_cast hb
  cases i with
  | m1 =>
    obtain ⟨γ₁, γ₂, hmem, h⟩ := sympInv_mem_doubleCoset_congrLift N p q hp hq hpq hqN
      1 1 q q one_pos one_pos hq.pos hq.pos rfl (one_dvd q) (one_dvd q)
      (hcop.mul_left hcop)
    refine ⟨γ₁, γ₂, hmem, h.trans ?_⟩
    rw [sympInv_heckeDiag]
    apply Subtype.ext
    simp only [heckeDiag_val, tpCosetRep_m1_val]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp)
  | m2 b =>
    let g₁ := gamma0Embed1 N (q : ℤ) y 1 x (by linarith)
    let g₂ := gamma0Embed1 N ((q : ℤ) * x) (-y) (-1) 1 (by linarith)
    let u := gamma0Upper N !![(b.1 : ℤ), 0; 0, 0]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    refine ⟨g₁, g₂ * u, Subgroup.mul_mem _ (gamma0Embed1_mem_congrLift hp hq hpq hqN _ _ _ _ _)
      (gamma0Upper_mem_congrLift hp hq hpq _ _), ?_⟩
    have hmid : sp4IntToGSp4Pos ℚ g₁.1 * petDiagT q hq.pos * sp4IntToGSp4Pos ℚ g₂.1 =
        heckeDiag 1 q q 1 one_pos hq.pos hq.pos one_pos (by ring) := by
      apply Subtype.ext
      change g₁.1.1.map (Int.castRingHom ℚ) * (petDiagT q hq.pos).1 *
          g₂.1.1.map (Int.castRingHom ℚ) = _
      simp only [g₁, g₂, gamma0Embed1_val, heckeDiagT_val, heckeDiag_val,
        Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
      congr 1
      · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (q : ℚ) * hbQ
      · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hbQ
    have hmul : sp4IntToGSp4Pos ℚ g₁.1 * petDiagT q hq.pos * sp4IntToGSp4Pos ℚ (g₂ * u).1 =
        heckeDiag 1 q q 1 one_pos hq.pos hq.pos one_pos (by ring) * sp4IntToGSp4Pos ℚ u.1 := by
      simp only [Subgroup.coe_mul, map_mul, ← mul_assoc, hmid]
    rw [hmul]; apply Subtype.ext
    change (heckeDiag 1 q q 1 one_pos hq.pos hq.pos one_pos (by ring)).1 *
        u.1.1.map (Int.castRingHom ℚ) = _
    simp only [u, gamma0Upper_val, heckeDiag_val, tpCosetRep_m2_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  | m3 a b => exact tpCosetRep_m3_mem_congrLift N p q hp hq hpq hqN a b
  | m4 b₀ b₁ b₂ =>
    let u := gamma0Upper N !![(b₀.1 : ℤ), (b₁.1 : ℤ); (b₁.1 : ℤ), (b₂.1 : ℤ)]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    refine ⟨1, u, gamma0Upper_mem_congrLift hp hq hpq _ _, ?_⟩
    rw [Subgroup.coe_one, map_one, one_mul]; apply Subtype.ext
    change (petDiagT q hq.pos).1 * u.1.1.map (Int.castRingHom ℚ) = _
    simp only [u, gamma0Upper_val, heckeDiagT_val, tpCosetRep_m4_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp)

private lemma t1CosetRep_b_fac (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) (c : Fin (q - 1)) :
    ∃ g₁ g₂ : Gamma0Siegel N, g₂ ∈ congrLiftSubgroup N p q ∧
      sp4IntToGSp4Pos ℚ g₁.1 * petDiagT1 q hq.pos * sp4IntToGSp4Pos ℚ g₂.1 =
        upperTriGSp4 !![(q : ℚ), 0; 0, (q : ℚ)] !![((c.1 + 1 : ℕ) : ℚ), 0; 0, 0]
          !![(q : ℚ), 0; 0, (q : ℚ)] ((q : ℚ) ^ 2) (pow_pos (Nat.cast_pos.mpr hq.pos) 2)
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two])
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm]) := by
  have hcop : Nat.Coprime q N := hq.coprime_iff_not_dvd.mpr hqN
  have hc_ndvd : ¬ q ∣ (c.1 + 1) := fun hd ↦ by
    have := Nat.le_of_dvd (Nat.succ_pos _) hd; omega
  have hcopc : Nat.Coprime q (N * (c.1 + 1)) :=
    hcop.mul_right (hq.coprime_iff_not_dvd.mpr hc_ndvd)
  let d₂ : ℤ := Nat.gcdA q (N * (c.1 + 1))
  let c₂ : ℤ := -Nat.gcdB q (N * (c.1 + 1))
  have hb : (q : ℤ) * d₂ - (N : ℤ) * ((c.1 + 1 : ℕ) : ℤ) * c₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab q (N * (c.1 + 1))
    rw [hcopc.gcd_eq_one, Nat.cast_one] at h
    dsimp only [d₂, c₂]; push_cast at h ⊢; linarith
  have hbQ : (q : ℚ) * (d₂ : ℚ) - (N : ℚ) * ((c.1 : ℚ) + 1) * (c₂ : ℚ) = 1 := by
    have hq' : (q : ℚ) * (d₂ : ℚ) - (N : ℚ) * ((c.1 + 1 : ℕ) : ℚ) * (c₂ : ℚ) = 1 := by
      exact_mod_cast hb
    simpa [Nat.cast_add, Nat.cast_one] using hq'
  let g₁ := gamma0Embed0 N 1 0 (-(q : ℤ) * c₂) 1 (by ring)
  let g₂ := gamma0Embed0 N (q : ℤ) ((c.1 + 1 : ℕ) : ℤ) c₂ d₂ (by linarith)
  refine ⟨g₁, g₂, gamma0Embed0_mem_congrLift hp hq hpq hqN _ _ _ _ _, ?_⟩
  apply Subtype.ext
  change (g₁.1.1.map (Int.castRingHom ℚ) * (petDiagT1 q hq.pos).1) *
      g₂.1.1.map (Int.castRingHom ℚ) = _
  simp only [g₁, g₂, gamma0Embed0_val, heckeDiagT1_val, upperTriGSp4_val,
    Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
  congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two])
  · ring
  · linear_combination (q : ℚ) * hbQ

private lemma t1CosetRep_c2_mem_congrLift (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) (a : Fin q) (b₀ : Fin (q ^ 2)) (b₁ : Fin q) :
    ∃ γ₁ γ₂ : Gamma0Siegel N, γ₂ ∈ congrLiftSubgroup N p q ∧
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 q hq.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        petT1Rep q hq.pos (.c2 a b₀ b₁) := by
  have hsiSwap : ((sp4IntToGSp4Pos ℚ (gamma0Swap N).1)⁻¹).1 =
      sympInvMat (sp4IntToGSp4Pos ℚ (gamma0Swap N).1).1 := by
    rw [gsp4Pos_inv_val, gspSimilitude_sp4Int_rat, inv_one, one_smul]
  let u := gamma0Upper N !![(b₀.1 : ℤ), -(b₁.1 : ℤ); -(b₁.1 : ℤ), 0]
    (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
  let l := gamma0Levi N !![1, 0; -(a.1 : ℤ), 1] !![1, (a.1 : ℤ); 0, 1]
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
  refine ⟨gamma0Swap N, u * (gamma0Swap N)⁻¹ * l, Subgroup.mul_mem _
    (Subgroup.mul_mem _ (gamma0Upper_mem_congrLift hp hq hpq _ _)
      (Subgroup.inv_mem _ (gamma0Swap_mem_congrLift hp hq hpq hqN)))
    (gamma0Levi_upperShear_mem_congrLift hp hq hpq _), ?_⟩
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, gsp4Pos_mul_val, hsiSwap]
  change (((gamma0Swap N).1.1.map (Int.castRingHom ℚ) * (petDiagT1 q hq.pos).1) *
      (u.1.1.map (Int.castRingHom ℚ) *
        sympInvMat ((gamma0Swap N).1.1.map (Int.castRingHom ℚ)) *
        l.1.1.map (Int.castRingHom ℚ))) = _
  simp only [u, l, gamma0Swap_val, gamma0Upper_val, gamma0Levi_val, heckeDiagT1_val,
    t1CosetRep_c2_val, Matrix.fromBlocks_map, sympInvMat_fromBlocks,
    Matrix.fromBlocks_multiply]
  congr 1
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext r s; fin_cases r <;> fin_cases s <;> simp
  · ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]
    ring

private lemma t1CosetRep_mem_congrLift (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) (i : PetT1Idx q) :
    ∃ γ₁ γ₂ : Gamma0Siegel N, γ₂ ∈ congrLiftSubgroup N p q ∧
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 q hq.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        petT1Rep q hq.pos i := by
  have hcop : Nat.Coprime q N := hq.coprime_iff_not_dvd.mpr hqN
  have hsiSwap : ((sp4IntToGSp4Pos ℚ (gamma0Swap N).1)⁻¹).1 =
      sympInvMat (sp4IntToGSp4Pos ℚ (gamma0Swap N).1).1 := by
    rw [gsp4Pos_inv_val, gspSimilitude_sp4Int_rat, inv_one, one_smul]
  cases i with
  | a0 =>
    obtain ⟨γ₁, γ₂, hmem, h⟩ := sympInv_mem_doubleCoset_congrLift N p q hp hq hpq hqN
      1 q (q ^ 2) q one_pos hq.pos (pow_pos hq.pos 2) hq.pos (by ring) (one_dvd _) (dvd_refl q)
      ((hcop.pow_left 2).mul_left hcop)
    have h' : sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 q hq.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (petDiagT1 q hq.pos) := h
    refine ⟨gamma0Swap N * γ₁, γ₂ * (gamma0Swap N)⁻¹, Subgroup.mul_mem _ hmem
      (Subgroup.inv_mem _ (gamma0Swap_mem_congrLift hp hq hpq hqN)), ?_⟩
    have hmul : sp4IntToGSp4Pos ℚ (gamma0Swap N * γ₁).1 * petDiagT1 q hq.pos *
        sp4IntToGSp4Pos ℚ (γ₂ * (gamma0Swap N)⁻¹).1 =
        sp4IntToGSp4Pos ℚ (gamma0Swap N).1 * sympInv (petDiagT1 q hq.pos) *
          (sp4IntToGSp4Pos ℚ (gamma0Swap N).1)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]; rw [← h']; group
    rw [hmul, sympInv_heckeDiagT1]
    apply Subtype.ext; rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hsiSwap]
    change ((gamma0Swap N).1.1.map (Int.castRingHom ℚ) * _) *
        sympInvMat ((gamma0Swap N).1.1.map (Int.castRingHom ℚ)) = _
    simp only [gamma0Swap_val, heckeDiag_val, t1CosetRep_a0_val,
      Matrix.fromBlocks_map, sympInvMat_fromBlocks, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  | a1 a =>
    obtain ⟨γ₁, γ₂, hmem, h⟩ := sympInv_mem_doubleCoset_congrLift N p q hp hq hpq hqN
      1 q (q ^ 2) q one_pos hq.pos (pow_pos hq.pos 2) hq.pos (by ring) (one_dvd _) (dvd_refl q)
      ((hcop.pow_left 2).mul_left hcop)
    have h' : sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 q hq.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        sympInv (petDiagT1 q hq.pos) := h
    let l := gamma0Levi N !![1, 0; -(a.1 : ℤ), 1] !![1, (a.1 : ℤ); 0, 1]
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
    refine ⟨γ₁, γ₂ * l, Subgroup.mul_mem _ hmem
      (gamma0Levi_upperShear_mem_congrLift hp hq hpq _), ?_⟩
    have hmul : sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 q hq.pos * sp4IntToGSp4Pos ℚ (γ₂ * l).1 =
        sympInv (petDiagT1 q hq.pos) * sp4IntToGSp4Pos ℚ l.1 := by
      simp only [Subgroup.coe_mul, map_mul, ← mul_assoc, h']
    rw [hmul, sympInv_heckeDiagT1]; apply Subtype.ext
    change _ * l.1.1.map (Int.castRingHom ℚ) = _
    simp only [l, gamma0Levi_val, heckeDiag_val, t1CosetRep_a1_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  | b1 c =>
    obtain ⟨g₁, g₂, hmem, hmid⟩ := t1CosetRep_b_fac N p q hp hq hpq hqN c
    refine ⟨gamma0Swap N * g₁, g₂ * (gamma0Swap N)⁻¹, Subgroup.mul_mem _ hmem
      (Subgroup.inv_mem _ (gamma0Swap_mem_congrLift hp hq hpq hqN)), ?_⟩
    have hmul : sp4IntToGSp4Pos ℚ (gamma0Swap N * g₁).1 * petDiagT1 q hq.pos *
        sp4IntToGSp4Pos ℚ (g₂ * (gamma0Swap N)⁻¹).1 =
        sp4IntToGSp4Pos ℚ (gamma0Swap N).1 *
          (sp4IntToGSp4Pos ℚ g₁.1 * petDiagT1 q hq.pos * sp4IntToGSp4Pos ℚ g₂.1) *
          (sp4IntToGSp4Pos ℚ (gamma0Swap N).1)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]; group
    rw [hmul, hmid]; apply Subtype.ext; rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hsiSwap]
    change ((gamma0Swap N).1.1.map (Int.castRingHom ℚ) * _) *
        sympInvMat ((gamma0Swap N).1.1.map (Int.castRingHom ℚ)) = _
    simp only [gamma0Swap_val, t1CosetRep_b1_val, upperTriGSp4_val,
      Matrix.fromBlocks_map, sympInvMat_fromBlocks, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  | b2 c t =>
    obtain ⟨g₁, g₂, hmem, hmid⟩ := t1CosetRep_b_fac N p q hp hq hpq hqN c
    let vL := gamma0Levi N !![1, 0; (t.1 : ℤ), 1] !![1, -(t.1 : ℤ); 0, 1]
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
    let vR := gamma0Levi N !![1, 0; -(t.1 : ℤ), 1] !![1, (t.1 : ℤ); 0, 1]
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
    refine ⟨vL * g₁, g₂ * vR, Subgroup.mul_mem _ hmem
      (gamma0Levi_upperShear_mem_congrLift hp hq hpq _), ?_⟩
    have hmul : sp4IntToGSp4Pos ℚ (vL * g₁).1 * petDiagT1 q hq.pos *
        sp4IntToGSp4Pos ℚ (g₂ * vR).1 =
        sp4IntToGSp4Pos ℚ vL.1 *
          (sp4IntToGSp4Pos ℚ g₁.1 * petDiagT1 q hq.pos * sp4IntToGSp4Pos ℚ g₂.1) *
          sp4IntToGSp4Pos ℚ vR.1 := by
      simp only [Subgroup.coe_mul, map_mul]; group
    rw [hmul, hmid]; apply Subtype.ext
    change (vL.1.1.map (Int.castRingHom ℚ) * _) * vR.1.1.map (Int.castRingHom ℚ) = _
    simp only [vL, vR, gamma0Levi_val, t1CosetRep_b2_val, upperTriGSp4_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> ring)
  | c1 b₀ b₁ =>
    let u := gamma0Upper N !![(b₀.1 : ℤ), (b₁.1 : ℤ); (b₁.1 : ℤ), 0]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    refine ⟨1, u, gamma0Upper_mem_congrLift hp hq hpq _ _, ?_⟩
    rw [Subgroup.coe_one, map_one, one_mul]; apply Subtype.ext
    change (petDiagT1 q hq.pos).1 * u.1.1.map (Int.castRingHom ℚ) = _
    simp only [u, gamma0Upper_val, heckeDiagT1_val, t1CosetRep_c1_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  | c2 a b₀ b₁ => exact t1CosetRep_c2_mem_congrLift N p q hp hq hpq hqN a b₀ b₁

private lemma exists_congr_one_coset_rep (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hqN : ¬ q ∣ N) {g₂ : GSp4Pos ℚ}
    (hg₂ : g₂ = petDiagT q hq.pos ∨ g₂ = petDiagT1 q hq.pos)
    (q₂ : gamma0SiegelRat N ⧸ (gammaConjInterRat N g₂).subgroupOf (gamma0SiegelRat N)) :
    ∃ b : Gamma0Siegel N,
      QuotientGroup.mk
        (⟨sp4IntToGSp4Pos ℚ b.1, ⟨b.1, b.2, rfl⟩⟩ : gamma0SiegelRat N) = q₂ ∧
      b.1.1.map (Int.castRingHom (ZMod (p ^ 2))) = 1 := by
  have hlift : ∀ u : Gamma0Siegel N, u ∈ congrLiftSubgroup N p q →
      QuotientGroup.mk (s := (gammaConjInterRat N g₂).subgroupOf (gamma0SiegelRat N))
        ⟨sp4IntToGSp4Pos ℚ u.1, ⟨u.1, u.2, rfl⟩⟩ = q₂ →
      ∃ b : Gamma0Siegel N,
        QuotientGroup.mk (s := (gammaConjInterRat N g₂).subgroupOf (gamma0SiegelRat N))
          ⟨sp4IntToGSp4Pos ℚ b.1, ⟨b.1, b.2, rfl⟩⟩ = q₂ ∧
        b.1.1.map (Int.castRingHom (ZMod (p ^ 2))) = 1 := by
    rintro u ⟨b, hbq, hbp⟩ huq
    refine ⟨b, ?_, hbp⟩
    rw [← huq, QuotientGroup.eq]
    change (sp4IntToGSp4Pos ℚ b.1)⁻¹ * sp4IntToGSp4Pos ℚ u.1 ∈ gammaConjInterRat N g₂
    rw [← map_inv, ← map_mul]
    have hcongr : ((b⁻¹ * u : Gamma0Siegel N).1.1).map (Int.castRingHom (ZMod (q ^ 2))) = 1 := by
      have hbi : (b⁻¹.1.1 * b.1.1).map (Int.castRingHom (ZMod (q ^ 2))) = 1 := by
        have h1 : b⁻¹.1.1 * b.1.1 = 1 := congrArg Subtype.val (inv_mul_cancel b.1)
        rw [h1]; ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
      change (b⁻¹.1.1 * u.1.1).map (Int.castRingHom (ZMod (q ^ 2))) = 1
      rw [Matrix.map_mul, ← hbq, ← Matrix.map_mul]
      exact hbi
    have hconj := (conj_mem_gamma0_of_congr_one hq hqN hg₂ (b⁻¹ * u) hcongr).1
    exact mem_gammaConjInterRat_iff.mpr ⟨⟨(b⁻¹ * u).1, (b⁻¹ * u).2, rfl⟩, hconj⟩
  induction q₂ using QuotientGroup.induction_on with
  | H a =>
    rcases hg₂ with rfl | rfl
    · obtain ⟨i, hi⟩ := tpCosetRep_exhaustive N q hq ((gamma0SiegelRat N).inv_mem a.2)
      obtain ⟨γ₁, γ₂, hmem, hfac⟩ := tpCosetRep_mem_congrLift N p q hp hq hpq hqN i
      refine hlift γ₂⁻¹ (Subgroup.inv_mem _ hmem) ?_
      rw [QuotientGroup.eq]
      change (sp4IntToGSp4Pos ℚ γ₂⁻¹.1)⁻¹ * a.1 ∈ gammaConjInterRat N (petDiagT q hq.pos)
      rw [Subgroup.coe_inv, map_inv, inv_inv, mem_gammaConjInterRat_iff]
      refine ⟨(gamma0SiegelRat N).mul_mem ⟨γ₂.1, γ₂.2, rfl⟩ a.2, ?_⟩
      have hrew : petDiagT q hq.pos * (sp4IntToGSp4Pos ℚ γ₂.1 * a.1) *
          (petDiagT q hq.pos)⁻¹ =
          (sp4IntToGSp4Pos ℚ γ₁.1)⁻¹ *
            (petDiagT q hq.pos * a.1⁻¹ * (tpCosetRep q hq.pos i)⁻¹)⁻¹ := by
        rw [← hfac]; group
      rw [hrew]
      exact (gamma0SiegelRat N).mul_mem
        ((gamma0SiegelRat N).inv_mem ⟨γ₁.1, γ₁.2, rfl⟩) ((gamma0SiegelRat N).inv_mem hi)
    · obtain ⟨i, hi⟩ := t1CosetRep_exhaustive N q hq hqN ((gamma0SiegelRat N).inv_mem a.2)
      obtain ⟨γ₁, γ₂, hmem, hfac⟩ := t1CosetRep_mem_congrLift N p q hp hq hpq hqN i
      refine hlift γ₂⁻¹ (Subgroup.inv_mem _ hmem) ?_
      rw [QuotientGroup.eq]
      change (sp4IntToGSp4Pos ℚ γ₂⁻¹.1)⁻¹ * a.1 ∈ gammaConjInterRat N (petDiagT1 q hq.pos)
      rw [Subgroup.coe_inv, map_inv, inv_inv, mem_gammaConjInterRat_iff]
      refine ⟨(gamma0SiegelRat N).mul_mem ⟨γ₂.1, γ₂.2, rfl⟩ a.2, ?_⟩
      have hrew : petDiagT1 q hq.pos * (sp4IntToGSp4Pos ℚ γ₂.1 * a.1) *
          (petDiagT1 q hq.pos)⁻¹ =
          (sp4IntToGSp4Pos ℚ γ₁.1)⁻¹ *
            (petDiagT1 q hq.pos * a.1⁻¹ * (petT1Rep q hq.pos i)⁻¹)⁻¹ := by
        rw [← hfac]; group
      rw [hrew]
      exact (gamma0SiegelRat N).mul_mem
        ((gamma0SiegelRat N).inv_mem ⟨γ₁.1, γ₁.2, rfl⟩) ((gamma0SiegelRat N).inv_mem hi)

private lemma bijective_of_injective_of_natCard_le {α β : Type*} (hα : Finite α) (hβ : Finite β)
    (f : α → β) (hf : Function.Injective f) (hle : Nat.card β ≤ Nat.card α) :
    Function.Bijective f := by
  have h1 : Nat.card α ≤ Nat.card β := Nat.card_le_card_of_injective f hf
  have heq : @Fintype.card α (@Fintype.ofFinite α hα) =
      @Fintype.card β (@Fintype.ofFinite β hβ) := by
    rw [← @Nat.card_eq_fintype_card α (@Fintype.ofFinite α hα),
      ← @Nat.card_eq_fintype_card β (@Fintype.ofFinite β hβ)]
    exact le_antisymm h1 hle
  exact (@Fintype.bijective_iff_injective_and_card α β
    (@Fintype.ofFinite α hα) (@Fintype.ofFinite β hβ) f).mpr ⟨hf, heq⟩

/-- Exact product-coset bijection for distinct good primes $p \ne q$ ($p, q \nmid N$):
$(\Gamma \⧸ \Gamma_{g_1}) \times (\Gamma \⧸ \Gamma_{g_2}) \simeq \Gamma \⧸ \Gamma_{g_2 g_1}$
with lifting representatives realizing $(g_2 b^{-1})(g_1 a^{-1}) = (g_2 g_1) h^{-1}$. -/
theorem exists_coprime_coset_equiv (N p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) {g₁ g₂ : GSp4Pos ℚ}
    (hg₁ : g₁ = petDiagT p hp.pos ∨ g₁ = petDiagT1 p hp.pos)
    (hg₂ : g₂ = petDiagT q hq.pos ∨ g₂ = petDiagT1 q hq.pos) :
    ∃ (a : (gamma0SiegelRat N ⧸
          (gammaConjInterRat N g₁).subgroupOf (gamma0SiegelRat N)) → gamma0SiegelRat N)
      (b : (gamma0SiegelRat N ⧸
          (gammaConjInterRat N g₂).subgroupOf (gamma0SiegelRat N)) → gamma0SiegelRat N)
      (e : (gamma0SiegelRat N ⧸
            (gammaConjInterRat N g₁).subgroupOf (gamma0SiegelRat N)) ×
          (gamma0SiegelRat N ⧸
            (gammaConjInterRat N g₂).subgroupOf (gamma0SiegelRat N)) ≃
          (gamma0SiegelRat N ⧸
            (gammaConjInterRat N (g₂ * g₁)).subgroupOf (gamma0SiegelRat N))),
      (∀ q₁, QuotientGroup.mk (a q₁) = q₁) ∧
      (∀ q₂, QuotientGroup.mk (b q₂) = q₂) ∧
      (∀ q₁ q₂,
        ∃ h : gamma0SiegelRat N,
          QuotientGroup.mk h = e (q₁, q₂) ∧
          (g₂ * (b q₂).1⁻¹) * (g₁ * (a q₁).1⁻¹) = (g₂ * g₁) * h.1⁻¹) := by
  let H₁ := (gammaConjInterRat N g₁).subgroupOf (gamma0SiegelRat N)
  let H₂ := (gammaConjInterRat N g₂).subgroupOf (gamma0SiegelRat N)
  let H₁₂ := (gammaConjInterRat N (g₂ * g₁)).subgroupOf (gamma0SiegelRat N)
  let a : (gamma0SiegelRat N ⧸ H₁) → gamma0SiegelRat N := Quotient.out
  choose bZ hbZq hbZp using exists_congr_one_coset_rep N p q hp hq hpq hqN hg₂
  let b : (gamma0SiegelRat N ⧸ H₂) → gamma0SiegelRat N := fun q₂ ↦
    ⟨sp4IntToGSp4Pos ℚ (bZ q₂).1, ⟨(bZ q₂).1, (bZ q₂).2, rfl⟩⟩
  have hbConj : ∀ q₂, g₁⁻¹ * (b q₂).1 * g₁ ∈ gamma0SiegelRat N := fun q₂ ↦
    (conj_mem_gamma0_of_congr_one hp hpN hg₁ (bZ q₂) (hbZp q₂)).2
  let hProd : (gamma0SiegelRat N ⧸ H₁) × (gamma0SiegelRat N ⧸ H₂) → gamma0SiegelRat N :=
    fun p₁₂ ↦ ⟨(a p₁₂.1).1 * (g₁⁻¹ * (b p₁₂.2).1 * g₁),
      (gamma0SiegelRat N).mul_mem (a p₁₂.1).2 (hbConj p₁₂.2)⟩
  let φ : (gamma0SiegelRat N ⧸ H₁) × (gamma0SiegelRat N ⧸ H₂) →
      (gamma0SiegelRat N ⧸ H₁₂) := fun p₁₂ ↦ QuotientGroup.mk (hProd p₁₂)
  have hprod_eq : ∀ q₁ q₂,
      (g₂ * (b q₂).1⁻¹) * (g₁ * (a q₁).1⁻¹) = (g₂ * g₁) * (hProd (q₁, q₂)).1⁻¹ := fun q₁ q₂ ↦ by
    dsimp only [hProd]; group
  have hinj : Function.Injective φ := by
    rintro ⟨q₁, q₂⟩ ⟨q₁', q₂'⟩ heq
    rw [QuotientGroup.eq] at heq
    have hgx : (g₂ * g₁) * ((hProd (q₁, q₂)).1⁻¹ * (hProd (q₁', q₂')).1) * (g₂ * g₁)⁻¹ ∈
        gamma0SiegelRat N := (mem_gammaConjInterRat_iff.mp heq).2
    have hrew : (g₂ * g₁) * ((hProd (q₁, q₂)).1⁻¹ * (hProd (q₁', q₂')).1) * (g₂ * g₁)⁻¹ =
        g₂ * ((b q₂).1⁻¹ * (g₁ * ((a q₁).1⁻¹ * (a q₁').1) * g₁⁻¹) * (b q₂').1) * g₂⁻¹ := by
      dsimp only [hProd]; group
    rw [hrew] at hgx
    let w : GSp4Pos ℚ := (b q₂).1⁻¹ * (g₁ * ((a q₁).1⁻¹ * (a q₁').1) * g₁⁻¹) * (b q₂').1
    have hw : w ∈ gamma0SiegelRat N := by
      refine mem_gamma0SiegelRat_of_coprime_conj hp hq hpq hqN hg₁ hg₂ ?_
        ⟨_, hgx, by dsimp only [w]; group⟩
      refine ⟨(g₁⁻¹ * (b q₂).1⁻¹ * g₁) * ((a q₁).1⁻¹ * (a q₁').1) * (g₁⁻¹ * (b q₂').1 * g₁),
        ?_, by dsimp only [w]; group⟩
      refine (gamma0SiegelRat N).mul_mem ((gamma0SiegelRat N).mul_mem ?_
        ((gamma0SiegelRat N).mul_mem ((gamma0SiegelRat N).inv_mem (a q₁).2) (a q₁').2))
        (hbConj q₂')
      have hinv := (gamma0SiegelRat N).inv_mem (hbConj q₂)
      have hinvEq : (g₁⁻¹ * (b q₂).1 * g₁)⁻¹ = g₁⁻¹ * (b q₂).1⁻¹ * g₁ := by group
      rwa [hinvEq] at hinv
    have hq₁ : q₁ = q₁' := by
      have ha1 : g₁ * ((a q₁).1⁻¹ * (a q₁').1) * g₁⁻¹ ∈ gamma0SiegelRat N := by
        have : g₁ * ((a q₁).1⁻¹ * (a q₁').1) * g₁⁻¹ = (b q₂).1 * w * (b q₂').1⁻¹ := by
          dsimp only [w]; group
        rw [this]
        exact (gamma0SiegelRat N).mul_mem
          ((gamma0SiegelRat N).mul_mem (b q₂).2 hw) ((gamma0SiegelRat N).inv_mem (b q₂').2)
      have hmk : QuotientGroup.mk (s := H₁) (a q₁) = QuotientGroup.mk (s := H₁) (a q₁') := by
        rw [QuotientGroup.eq]
        exact mem_gammaConjInterRat_iff.mpr
          ⟨(gamma0SiegelRat N).mul_mem ((gamma0SiegelRat N).inv_mem (a q₁).2) (a q₁').2, ha1⟩
      simpa [a, Quotient.out_eq] using hmk
    subst hq₁
    have hq₂ : q₂ = q₂' := by
      have hgx' : g₂ * ((b q₂).1⁻¹ * (b q₂').1) * g₂⁻¹ ∈ gamma0SiegelRat N := by
        simpa [inv_mul_cancel, mul_one, mul_inv_cancel] using hgx
      have hmk : QuotientGroup.mk (s := H₂) (b q₂) = QuotientGroup.mk (s := H₂) (b q₂') := by
        rw [QuotientGroup.eq]
        exact mem_gammaConjInterRat_iff.mpr
          ⟨(gamma0SiegelRat N).mul_mem ((gamma0SiegelRat N).inv_mem (b q₂).2) (b q₂').2, hgx'⟩
      simpa [b, hbZq] using hmk
    exact Prod.ext rfl hq₂
  have hfin₁ : Finite (gamma0SiegelRat N ⧸ H₁) := by
    rcases hg₁ with rfl | rfl
    · have := heckeDegree_T N p hp hpN
      have hne : heckeDegree N (petDiagT p hp.pos) ≠ 0 := by rw [this]; positivity
      exact Nat.finite_of_card_ne_zero hne
    · exact (heckeDegree_T1_le N p hp).1
  have hfin₂ : Finite (gamma0SiegelRat N ⧸ H₂) := by
    rcases hg₂ with rfl | rfl
    · have := heckeDegree_T N q hq hqN
      have hne : heckeDegree N (petDiagT q hq.pos) ≠ 0 := by rw [this]; positivity
      exact Nat.finite_of_card_ne_zero hne
    · exact (heckeDegree_T1_le N q hq).1
  have hH12 : H₁₂ = H₁ ⊓ H₂ := by
    ext x
    simp only [H₁₂, H₁, H₂, Subgroup.mem_inf, Subgroup.mem_subgroupOf,
      gammaConjInterRat_mul_eq_inf N p q hp hq hpq hpN hqN hg₁ hg₂]
  let diagMap : (gamma0SiegelRat N ⧸ H₁₂) →
      (gamma0SiegelRat N ⧸ H₁) × (gamma0SiegelRat N ⧸ H₂) :=
    Quotient.lift (fun x ↦ (QuotientGroup.mk (s := H₁) x, QuotientGroup.mk (s := H₂) x))
      fun x y hxy ↦ by
        change (QuotientGroup.leftRel H₁₂) x y at hxy
        rw [QuotientGroup.leftRel_apply, hH12] at hxy
        exact Prod.ext (QuotientGroup.eq.mpr hxy.1) (QuotientGroup.eq.mpr hxy.2)
  have hdiagInj : Function.Injective diagMap := by
    intro q₁ q₂ h
    induction q₁ using QuotientGroup.induction_on with
    | H x =>
      induction q₂ using QuotientGroup.induction_on with
      | H y =>
        rw [QuotientGroup.eq, hH12]
        exact ⟨QuotientGroup.eq.mp (congrArg Prod.fst h),
          QuotientGroup.eq.mp (congrArg Prod.snd h)⟩
  have hfin₁₂ : Finite (gamma0SiegelRat N ⧸ H₁₂) := Finite.of_injective diagMap hdiagInj
  have hfinProd : Finite ((gamma0SiegelRat N ⧸ H₁) × (gamma0SiegelRat N ⧸ H₂)) :=
    Prod.finite_iff.mpr ⟨hfin₁, hfin₂⟩
  have hle : Nat.card (gamma0SiegelRat N ⧸ H₁₂) ≤
      Nat.card ((gamma0SiegelRat N ⧸ H₁) × (gamma0SiegelRat N ⧸ H₂)) :=
    Nat.card_le_card_of_injective diagMap hdiagInj
  have hbij : Function.Bijective φ :=
    bijective_of_injective_of_natCard_le hfinProd hfin₁₂ φ hinj hle
  refine ⟨a, b, Equiv.ofBijective φ hbij, fun q₁ ↦ Quotient.out_eq q₁, hbZq,
    fun q₁ q₂ ↦ ⟨hProd (q₁, q₂), rfl, hprod_eq q₁ q₂⟩⟩

end CoprimeCosetLift

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoprime
