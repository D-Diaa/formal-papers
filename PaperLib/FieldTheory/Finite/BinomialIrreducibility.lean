/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.Ring.Identities
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# Irreducibility of Binomials over Finite Fields

This module establishes Lidl and Niederreiter's complete characterization of irreducible binomials
`X ^ η - C a` over an arbitrary finite field `F` (Lidl--Niederreiter, *Finite Fields*, 2nd ed.,
1997, Theorem 3.75), together with finite-field cyclic `p`-th-power criteria, degree-`0`/`1` and
vanishing-constant boundary results, automatic coprimality of the degree with `Nat.card F`, and
concrete positive and sharpness prime-field witnesses. All results are proved unconditionally under
standard Lean axioms.

## Main results

* `PaperLib.FiniteField.exists_pow_eq_iff_gcd_dvd_card_sub_one_div`,
  `PaperLib.FiniteField.exists_pow_eq_units_iff`, `PaperLib.FiniteField.exists_pow_eq_iff`,
  `PaperLib.FiniteField.forall_pow_ne_iff`: cyclic-group `n`-th and prime-th power criteria over
  an arbitrary finite field `F` in terms of `orderOf` and `(Nat.card F - 1) / orderOf a`.
* `PaperLib.FiniteField.irreducible_X_pow_sub_C_iff`: **Lidl--Niederreiter's binomial
  irreducibility theorem**: for `2 ≤ η` and `a ≠ 0` in a finite field `F`, `X ^ η - C a` is
  irreducible in `F[X]` if and only if for every prime `p ∣ η`, `p ∣ orderOf a` and
  `¬ p ∣ (Nat.card F - 1) / orderOf a`, and whenever `4 ∣ η`, `Nat.card F % 4 = 1`.
* `PaperLib.FiniteField.irreducible_X_pow_sub_C_iff_one_or_ge`,
  `PaperLib.FiniteField.irreducible_X_pow_one_sub_C`,
  `PaperLib.FiniteField.not_irreducible_X_pow_zero_sub_C`,
  `PaperLib.FiniteField.not_irreducible_X_pow_sub_C_zero`,
  `PaperLib.FiniteField.coprime_natCard_of_irreducible_X_pow_sub_C`: extension of the criterion
  to `1 ≤ η`, degenerate boundary lemmas at `η = 0`, `η = 1`, and `a = 0`, and automatic
  coprimality `Nat.Coprime η (Nat.card F)`.
* Concrete prime-field evaluations: `PaperLib.FiniteField.irreducible_X_sq_add_one_zmod_three`,
  `PaperLib.FiniteField.irreducible_X_pow_four_sub_C_two_zmod_five`,
  `PaperLib.FiniteField.irreducible_X_pow_six_sub_C_three_zmod_seven`, and
`PaperLib.FiniteField.forall_prime_dvd_four_and_not_irreducible_X_pow_four_sub_C_three_zmod_seven`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, Theorem 3.75,
  doi:10.1017/cbo9780511525926.
* S. Lang, *Algebra*, rev. 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York,
  2002, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

finite field, binomial, irreducibility, Lidl-Niederreiter, cyclic group
-/

public section

open Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField

/-! ### 1. Power Criteria via the Cyclic Unit Group -/

section PowerCriterion

private theorem orderOf_units_mk0 {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    orderOf (Units.mk0 a ha) = orderOf a :=
  (orderOf_units (y := Units.mk0 a ha)).symm

private theorem orderOf_dvd_natCard_sub_one {F : Type*} [Field F]
    {a : F} (ha : a ≠ 0) : orderOf a ∣ Nat.card F - 1 := by
  rw [← orderOf_units_mk0 ha, ← Nat.card_units]
  exact orderOf_dvd_natCard _

private theorem orderOf_pos_of_ne_zero {F : Type*} [Field F] [Finite F]
    {a : F} (ha : a ≠ 0) : 0 < orderOf a :=
  Nat.pos_of_dvd_of_pos (orderOf_dvd_natCard_sub_one ha)
    (Nat.sub_pos_of_lt Finite.one_lt_card)

private theorem exists_pow_eq_iff_units {F : Type*} [Field F] {n : ℕ} (hn : n ≠ 0)
    {a : F} (ha : a ≠ 0) :
    (∃ b : F, b ^ n = a) ↔ ∃ v : Fˣ, v ^ n = Units.mk0 a ha := by
  constructor
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := fun h ↦ ha (by rw [← hb, h, zero_pow hn])
    exact ⟨Units.mk0 b hb0, Units.ext (by simp [hb])⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, by simpa using congrArg Units.val hv⟩

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F`, a nonzero element `a : F` is an `n`-th power (`n ≠ 0`) if and only
if `Nat.gcd (Nat.card F - 1) n` divides `(Nat.card F - 1) / orderOf a`. -/
theorem exists_pow_eq_iff_gcd_dvd_card_sub_one_div {n : ℕ} (hn : n ≠ 0) {a : F} (ha : a ≠ 0) :
    (∃ b : F, b ^ n = a) ↔
      Nat.gcd (Nat.card F - 1) n ∣ (Nat.card F - 1) / orderOf a := by
  let u : Fˣ := Units.mk0 a ha
  rw [exists_pow_eq_iff_units hn ha]
  change u ∈ (powMonoidHom n : Fˣ →* Fˣ).range ↔ _
  rw [IsCyclic.mem_range_powMonoidHom_iff n u, Nat.card_units, ← orderOf_dvd_iff_pow_eq_one,
    orderOf_units_mk0 ha]
  have hdiv :
      orderOf a ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) n ↔
        Nat.gcd (Nat.card F - 1) n * orderOf a ∣ Nat.card F - 1 :=
    Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)
  have hdiv' :
      Nat.gcd (Nat.card F - 1) n ∣ (Nat.card F - 1) / orderOf a ↔
        orderOf a * Nat.gcd (Nat.card F - 1) n ∣ Nat.card F - 1 :=
    Nat.dvd_div_iff_mul_dvd (orderOf_dvd_natCard_sub_one ha)
  rw [hdiv, hdiv', mul_comm]

/-- Unit-group prime power criterion over a finite field `F`: for prime `p`, a unit `u : Fˣ` is a
`p`-th power in `Fˣ` if and only if `p ∣ Nat.card F - 1 → p ∣ (Nat.card F - 1) / orderOf u`. -/
theorem exists_pow_eq_units_iff {p : ℕ} (hp : p.Prime) (u : Fˣ) :
    (∃ v : Fˣ, v ^ p = u) ↔ (p ∣ Nat.card F - 1 → p ∣ (Nat.card F - 1) / orderOf u) := by
  have huv : (∃ v : Fˣ, v ^ p = u) ↔ ∃ b : F, b ^ p = (u : F) := by
    simpa [Units.mk0] using (exists_pow_eq_iff_units hp.ne_zero u.ne_zero).symm
  rw [huv, exists_pow_eq_iff_gcd_dvd_card_sub_one_div hp.ne_zero u.ne_zero, orderOf_units]
  by_cases hpN : p ∣ Nat.card F - 1
  · rw [Nat.gcd_eq_right hpN]
    exact ⟨fun h _ ↦ h, fun h ↦ h hpN⟩
  · have hcop : Nat.Coprime (Nat.card F - 1) p := (hp.coprime_iff_not_dvd.mpr hpN).symm
    rw [hcop.gcd_eq_one]
    exact ⟨fun _ h ↦ absurd h hpN, fun _ ↦ one_dvd _⟩

/-- Over a finite field `F`, a nonzero element `a : F` is a `p`-th power for prime `p` if and only
if `p ∣ Nat.card F - 1 → p ∣ (Nat.card F - 1) / orderOf a`. -/
theorem exists_pow_eq_iff {p : ℕ} (hp : p.Prime) {a : F} (ha : a ≠ 0) :
    (∃ b : F, b ^ p = a) ↔ (p ∣ Nat.card F - 1 → p ∣ (Nat.card F - 1) / orderOf a) := by
  rw [exists_pow_eq_iff_units hp.ne_zero ha, exists_pow_eq_units_iff hp, orderOf_units_mk0 ha]

/-- Over a finite field `F`, a nonzero element `a : F` fails to be a `p`-th power for prime `p`
if and only if `p ∣ orderOf a` and `¬ p ∣ (Nat.card F - 1) / orderOf a`. -/
theorem forall_pow_ne_iff {p : ℕ} (hp : p.Prime) {a : F} (ha : a ≠ 0) :
    (∀ b : F, b ^ p ≠ a) ↔ p ∣ orderOf a ∧ ¬ p ∣ (Nat.card F - 1) / orderOf a := by
  rw [← not_exists, exists_pow_eq_iff hp ha, not_imp]
  refine ⟨fun ⟨hpN, hp_ndvd⟩ ↦ ⟨?_, hp_ndvd⟩, fun ⟨hp_ord, hp_ndvd⟩ ↦ ⟨?_, hp_ndvd⟩⟩
  · have hmul : orderOf a * ((Nat.card F - 1) / orderOf a) = Nat.card F - 1 :=
      Nat.mul_div_cancel' (orderOf_dvd_natCard_sub_one ha)
    rw [← hmul] at hpN
    exact (hp.dvd_mul.mp hpN).resolve_right hp_ndvd
  · exact dvd_trans hp_ord (orderOf_dvd_natCard_sub_one ha)

end PowerCriterion

/-! ### 2. Lidl--Niederreiter Binomial Irreducibility Theorem -/

section MainTheorem

private theorem padicValNat_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def n hp]

private theorem padicValNat_mul_of_ne_zero {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp only [padicValNat_eq_factorization hp, Nat.factorization_mul ha hb, Finsupp.add_apply]

private theorem padicValNat_le_of_dvd {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) : padicValNat p a ≤ padicValNat p b := by
  simp only [padicValNat_eq_factorization hp]
  exact (Nat.factorization_le_iff_dvd ha hb).mpr hab p

private theorem one_le_multiplicity_of_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hpn : p ∣ n) :
    1 ≤ padicValNat p n := by
  rw [padicValNat_eq_factorization hp]
  exact hp.factorization_pos_of_dvd hn hpn

private theorem pow_padicValNat_dvd_of_le {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hk : k ≤ padicValNat p n) : p ^ k ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero k hp.ne_zero) hn]
  intro q
  by_cases hq : q = p
  · subst hq
    simpa [hp.factorization, padicValNat_eq_factorization hp] using hk
  · simp [hp.factorization_pow, hq]

private theorem exists_neg_four_mul_pow_four_eq_of_mod_four_eq_three {F : Type*} [Field F]
    [Finite F] {a : F} (ha : a ≠ 0) (hnsq : ∀ b : F, b ^ 2 ≠ a) (hmod : Nat.card F % 4 = 3) :
    ∃ c : F, -4 * c ^ 4 = a := by
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
  have hodd_card : Fintype.card F % 2 = 1 := by omega
  have hchar : ringChar F ≠ 2 := by
    intro h2
    have hev := FiniteField.even_card_of_char_two (F := F) h2
    omega
  have h2_ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h4_ne : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2_ne h2_ne
  have hodd_half : Odd (Fintype.card F / 2) := by
    rw [Nat.odd_iff]
    omega
  have ha_pow : a ^ (Fintype.card F / 2) = -1 := by
    refine (FiniteField.pow_dichotomy hchar ha).resolve_left fun h1 ↦ ?_
    obtain ⟨w, hw⟩ := (FiniteField.isSquare_iff hchar ha).mpr h1
    exact hnsq w (by rw [sq, hw])
  have hneg_a_sq : IsSquare (-a) := by
    refine (FiniteField.isSquare_iff hchar (neg_ne_zero.mpr ha)).mpr ?_
    rw [show (-a) = (-1 : F) * a by ring, mul_pow, hodd_half.neg_one_pow, ha_pow]
    ring
  obtain ⟨w, hw⟩ := hneg_a_sq
  let d : F := w / 2
  have hd_sq : d ^ 2 = -a / 4 := by
    have h4 : (4 : F) = 2 ^ 2 := by norm_num
    dsimp [d]
    rw [div_pow, h4, sq, ← hw]
  have hd0 : d ≠ 0 := by
    intro hd
    rw [hd, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hd_sq
    rcases hd_sq with hna | h40
    · exact ha (neg_eq_zero.mp hna)
    · exact h4_ne h40
  obtain ⟨c, hc⟩ : ∃ c : F, c ^ 2 = d ∨ c ^ 2 = -d := by
    rcases FiniteField.pow_dichotomy hchar hd0 with h1 | hm1
    · obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar hd0).mpr h1
      exact ⟨c, Or.inl (by rw [sq, hc])⟩
    · have hnd : (-d) ^ (Fintype.card F / 2) = 1 := by
        rw [show (-d) = (-1 : F) * d by ring, mul_pow, hodd_half.neg_one_pow, hm1]
        ring
      obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar (neg_ne_zero.mpr hd0)).mpr hnd
      exact ⟨c, Or.inr (by rw [sq, hc])⟩
  refine ⟨c, ?_⟩
  have hc4 : c ^ 4 = -a / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    rcases hc with h | h
    · rw [h, hd_sq]
    · rw [h, neg_sq, hd_sq]
  have hmul : 4 * c ^ 4 = -a := by
    have h := congrArg (fun x : F ↦ 4 * x) hc4
    simpa [mul_div_cancel₀ (-a) h4_ne] using h
  linear_combination -hmul

private theorem not_irreducible_of_eq_neg_four_mul_pow_four {F : Type*} [Field F]
    {η : ℕ} (hη : 2 ≤ η) (h4 : 4 ∣ η) {a c : F} (hc : -4 * c ^ 4 = a) :
    ¬ Irreducible (X ^ η - C a) := by
  intro H
  obtain ⟨l, rfl⟩ := h4
  have hl_pos : 0 < l := by omega
  let p₁ : F[X] := X ^ 2 - C (2 * c) * X + C (2 * c ^ 2)
  let p₂ : F[X] := X ^ 2 + C (2 * c) * X + C (2 * c ^ 2)
  have hp₁_deg : p₁.natDegree = 2 := by simp only [p₁]; compute_degree!
  have hp₂_deg : p₂.natDegree = 2 := by simp only [p₂]; compute_degree!
  have hfac : (X ^ (4 * l) - C a : F[X]) = p₁.comp (X ^ l) * p₂.comp (X ^ l) := by
    rw [← hc]
    simp only [p₁, p₂, sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
    simp only [map_mul, map_neg, map_pow, map_ofNat, pow_mul]
    linear_combination pow_four_add_four_mul_pow_four' (a := (X : F[X]) ^ l) (b := C c)
  have hnot_unit : ∀ q : F[X], q.natDegree = 2 → ¬ IsUnit (q.comp (X ^ l)) := by
    intro q hq hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_comp, hq, natDegree_X_pow] at h0
    exact absurd h0 (Nat.mul_pos (by decide) hl_pos).ne'
  rcases (hfac ▸ H).isUnit_or_isUnit rfl with hu | hu
  · exact hnot_unit p₁ hp₁_deg hu
  · exact hnot_unit p₂ hp₂_deg hu

private theorem irreducible_X_pow_sub_C_mp {F : Type*} [Field F] [Finite F]
    {η : ℕ} (hη : 2 ≤ η) {a : F} (ha : a ≠ 0) (H : Irreducible (X ^ η - C a)) :
    (∀ p : ℕ, p.Prime → p ∣ η → p ∣ orderOf a ∧ ¬ p ∣ (Nat.card F - 1) / orderOf a) ∧
      (4 ∣ η → Nat.card F % 4 = 1) := by
  have hprimes :
      ∀ p : ℕ, p.Prime → p ∣ η → p ∣ orderOf a ∧ ¬ p ∣ (Nat.card F - 1) / orderOf a := by
    intro p hp hpη
    exact (forall_pow_ne_iff hp ha).mp (pow_ne_of_irreducible_X_pow_sub_C H hpη hp.ne_one)
  refine ⟨hprimes, fun h4 ↦ ?_⟩
  have h2_dvd_eta : 2 ∣ η := dvd_trans (by decide : 2 ∣ 4) h4
  have h2_ord : 2 ∣ orderOf a := (hprimes 2 Nat.prime_two h2_dvd_eta).1
  have h2_card : 2 ∣ Nat.card F - 1 := dvd_trans h2_ord (orderOf_dvd_natCard_sub_one ha)
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  by_contra hne1
  have hmod3 : Nat.card F % 4 = 3 := by omega
  have hnsq : ∀ b : F, b ^ 2 ≠ a := pow_ne_of_irreducible_X_pow_sub_C H h2_dvd_eta (by decide)
  obtain ⟨c, hc⟩ := exists_neg_four_mul_pow_four_eq_of_mod_four_eq_three ha hnsq hmod3
  exact not_irreducible_of_eq_neg_four_mul_pow_four hη h4 hc H

private theorem padicValNat_eta_add_orderOf_eq_padicValNat_root {F K : Type*}
    [Field F] [Finite F] [Field K] [Finite K] [Algebra F K]
    {η : ℕ} (hη : 2 ≤ η) {a : F} (ha : a ≠ 0) {α : K} (hα0 : α ≠ 0)
    (hα_pow : α ^ η = algebraMap F K a) {p : ℕ} (hp : p.Prime) (hp_ord : p ∣ orderOf a) :
    padicValNat p η + padicValNat p (orderOf a) = padicValNat p (orderOf α) := by
  let g := Nat.gcd (orderOf α) η
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ (by omega : 0 < η)).ne'
  have hα_ord0 : orderOf α ≠ 0 := (orderOf_pos_of_ne_zero hα0).ne'
  have ha_ord0 : orderOf a ≠ 0 := (orderOf_pos_of_ne_zero ha).ne'
  have hord_pow : orderOf α = orderOf a * g := by
    let u : Kˣ := Units.mk0 α hα0
    have hinj : orderOf (algebraMap F K a) = orderOf a :=
      orderOf_injective (algebraMap F K : F →* K) (algebraMap F K).injective a
    have hu_pow : (u ^ η : Kˣ) = Units.mk0 (algebraMap F K a) (by
      rw [← hα_pow]; exact pow_ne_zero η hα0) := Units.ext (by simp [u, hα_pow])
    have hu_ord : orderOf u = orderOf α := (orderOf_units (y := u)).symm
    have hpow_ord : orderOf (u ^ η) = orderOf (algebraMap F K a) := by
      rw [hu_pow]
      exact (orderOf_units (G := K) (y := Units.mk0 (algebraMap F K a) _)).symm
    have hdiv_eq := orderOf_pow (x := u) (n := η)
    rw [hpow_ord, hinj, hu_ord] at hdiv_eq
    change orderOf α = orderOf a * (orderOf α).gcd η
    rw [hdiv_eq]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hadd : padicValNat p (orderOf α) = padicValNat p (orderOf a) + padicValNat p g := by
    rw [hord_pow, padicValNat_mul_of_ne_zero hp ha_ord0 hg0]
  have hle : padicValNat p g ≤ padicValNat p η :=
    padicValNat_le_of_dvd hp hg0 (by omega) (Nat.gcd_dvd_right _ _)
  have hge : padicValNat p η ≤ padicValNat p g := by
    by_contra hlt
    have hlt' : padicValNat p g < padicValNat p η := Nat.lt_of_not_ge hlt
    have h1 : 1 ≤ padicValNat p (orderOf a) := one_le_multiplicity_of_dvd hp ha_ord0 hp_ord
    have hdvd_eta : p ^ (padicValNat p g + 1) ∣ η :=
      pow_padicValNat_dvd_of_le hp (by omega) hlt'
    have hdvd_ord : p ^ (padicValNat p g + 1) ∣ orderOf α :=
      pow_padicValNat_dvd_of_le hp hα_ord0 (by omega)
    have hdvd_g : p ^ (padicValNat p g + 1) ∣ g := Nat.dvd_gcd hdvd_ord hdvd_eta
    rw [padicValNat_eq_factorization hp] at hdvd_g
    exact Nat.pow_succ_factorization_not_dvd hg0 hp hdvd_g
  rw [le_antisymm hle hge] at hadd
  omega

private theorem padicValNat_eta_le_deg_of_lte {F : Type*} [Field F] [Finite F]
    {η d : ℕ} (hd : 1 ≤ d) {a : F} (ha : a ≠ 0)
    (hprimes :
      ∀ p : ℕ, p.Prime → p ∣ η → p ∣ orderOf a ∧ ¬ p ∣ (Nat.card F - 1) / orderOf a)
    (hfour : 4 ∣ η → Nat.card F % 4 = 1)
    (hval_dvd :
      ∀ p : ℕ, p.Prime → p ∣ η →
        padicValNat p η + padicValNat p (orderOf a) ≤ padicValNat p (Nat.card F ^ d - 1)) :
    ∀ p : ℕ, p.Prime → p ∣ η → padicValNat p η ≤ padicValNat p d := by
  let q := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have ha_ord0 : orderOf a ≠ 0 := (orderOf_pos_of_ne_zero ha).ne'
  have hq1_0 : q - 1 ≠ 0 := by omega
  intro p hp hpη
  obtain ⟨hp_ord, hp_ndvd⟩ := hprimes p hp hpη
  -- Step 1: Identify `v_p(q - 1)` with `v_p(orderOf a)` via `p ∤ (q - 1) / orderOf a`.
  have hval_a : padicValNat p (q - 1) = padicValNat p (orderOf a) := by
    have hmul : orderOf a * ((q - 1) / orderOf a) = q - 1 :=
      Nat.mul_div_cancel' (orderOf_dvd_natCard_sub_one ha)
    have hrem0 : (q - 1) / orderOf a ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hq1_0 hmul.symm
    have h0 : padicValNat p ((q - 1) / orderOf a) = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hp_ndvd
    rw [← hmul, padicValNat_mul_of_ne_zero hp ha_ord0 hrem0, h0, add_zero]
  have hineq : padicValNat p η + padicValNat p (q - 1) ≤ padicValNat p (q ^ d - 1) := by
    rw [hval_a]
    exact hval_dvd p hp hpη
  -- Step 2: Apply Lifting-the-Exponent in the dyadic (`4 ∣ η` vs `η ≡ 2 mod 4`) and odd cases.
  by_cases hp2 : p = 2
  · subst hp2
    by_cases h4η : 4 ∣ η
    · have hmod1 : q % 4 = 1 := hfour h4η
      have hlte : padicValNat 2 (q ^ d - 1) = padicValNat 2 (q - 1) + padicValNat 2 d :=
        Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_one hq2 hd hmod1
      omega
    · have hη_mod : η % 4 = 2 := by omega
      have hval_η : padicValNat 2 η = 1 := Nat.padicValNat_two_eq_one_of_mod_four_eq_two hη_mod
      have h2q : 2 ∣ q - 1 := dvd_trans hp_ord (orderOf_dvd_natCard_sub_one ha)
      have hd_even : Even d := by
        by_contra hnot_even
        have hd_odd : Odd d := Nat.not_even_iff_odd.mp hnot_even
        rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with hmod1 | hmod3
        · have hlte := Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_one hq2 hd hmod1
          have hd0 : padicValNat 2 d = 0 := by
            rw [Nat.padicValNat_def]
            exact multiplicity_eq_zero_of_not_dvd hd_odd.not_two_dvd_nat
          omega
        · have hlte := Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_odd hmod3 hd_odd
          have h1 : 1 ≤ padicValNat 2 (q - 1) := one_le_multiplicity_of_dvd Nat.prime_two hq1_0 h2q
          omega
      have h2d : 2 ∣ d := even_iff_two_dvd.mp hd_even
      have h1d : 1 ≤ padicValNat 2 d := one_le_multiplicity_of_dvd Nat.prime_two (by omega) h2d
      omega
  · have hlte_dvd : Nat.lteModulus p ∣ q - 1 := by
      rw [Nat.lteModulus_of_ne_two hp2]
      exact dvd_trans hp_ord (orderOf_dvd_natCard_sub_one ha)
    have hlte := Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one hp hq2 hd hlte_dvd
    omega

private theorem irreducible_X_pow_sub_C_mpr {F : Type*} [Field F] [Finite F]
    {η : ℕ} (hη : 2 ≤ η) {a : F} (ha : a ≠ 0)
    (hprimes :
      ∀ p : ℕ, p.Prime → p ∣ η → p ∣ orderOf a ∧ ¬ p ∣ (Nat.card F - 1) / orderOf a)
    (hfour : 4 ∣ η → Nat.card F % 4 = 1) : Irreducible (X ^ η - C a) := by
  -- Step 1: Pick an irreducible factor `g` of degree `d ≤ η`; suffice `d = η`.
  let P : F[X] := X ^ η - C a
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) a
  have hP_nu : ¬ IsUnit P := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_X_pow_sub_C (by omega : 0 < η),
      Nat.cast_eq_zero]
    omega
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hP_nu hP0
  suffices hdeg_eq : g.natDegree = η from
    (Polynomial.associated_of_dvd_of_natDegree_le hg_dvd hP0
      (hdeg_eq.trans (Polynomial.natDegree_X_pow_sub_C (n := η) (a := a)).symm).ge).irreducible
      hg_irr
  -- Step 2: Work in the finite extension `K = F[X] / (g)` with root `α`, where `α ^ η = a`.
  let d := g.natDegree
  have hd_pos : 0 < d :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg_irr)
  have hd_le : d ≤ η :=
    (Polynomial.natDegree_le_of_dvd hg_dvd hP0).trans_eq
      (Polynomial.natDegree_X_pow_sub_C (n := η) (a := a))
  have hg_fact : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hfinrank : Module.finrank F K = d := by
    rw [(AdjoinRoot.powerBasis hg_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim hg_irr.ne_zero]
  have hfin_mod : Module.Finite F K := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have hfin_K : Finite K := Module.finite_of_finite F
  have hcardK : Nat.card K = Nat.card F ^ d := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K), hfinrank]
  have hα_pow : α ^ η = algebraMap F K a := by
    have hev :=
      Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hg_dvd (AdjoinRoot.eval₂_root g)
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
      sub_eq_zero, ← AdjoinRoot.algebraMap_eq] at hev
    exact hev
  have hα0 : α ≠ 0 := by
    intro h0
    have h1 : algebraMap F K a = 0 := by rw [← hα_pow, h0, zero_pow (by omega)]
    exact ha ((map_eq_zero (algebraMap F K)).mp h1)
  -- Step 3: Bound `v_p(η) + v_p(orderOf a) ≤ v_p(q^d - 1)` and deduce `η ∣ d` via LTE.
  have hval_dvd :
      ∀ p : ℕ, p.Prime → p ∣ η →
        padicValNat p η + padicValNat p (orderOf a) ≤ padicValNat p (Nat.card F ^ d - 1) := by
    intro p hp hpη
    have heq := padicValNat_eta_add_orderOf_eq_padicValNat_root hη ha hα0 hα_pow hp
      (hprimes p hp hpη).1
    have hord_dvd : orderOf α ∣ Nat.card F ^ d - 1 := by
      rw [← hcardK]
      exact orderOf_dvd_natCard_sub_one hα0
    have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have hpow_gt1 : 1 < Nat.card F ^ d := one_lt_pow₀ (by omega) (by omega)
    have hne0 : Nat.card F ^ d - 1 ≠ 0 := by omega
    have hord0 : orderOf α ≠ 0 := (orderOf_pos_of_ne_zero hα0).ne'
    exact heq.trans_le (padicValNat_le_of_dvd hp hord0 hne0 hord_dvd)
  have hle_val := padicValNat_eta_le_deg_of_lte hd_pos ha hprimes hfour hval_dvd
  have hη_dvd_d : η ∣ d := by
    rw [← Nat.factorization_le_iff_dvd (by omega) hd_pos.ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hpη : p ∣ η
      · simp only [← padicValNat_eq_factorization hp]
        exact hle_val p hp hpη
      · rw [Nat.factorization_eq_zero_of_not_dvd hpη]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  exact le_antisymm hd_le (Nat.le_of_dvd hd_pos hη_dvd_d)

/-- **Lidl--Niederreiter's Binomial Irreducibility Theorem** (*Finite Fields*, Theorem 3.75):
for any finite field `F`, integer `η ≥ 2`, and nonzero `a : F`, the binomial `X ^ η - C a` is
irreducible in `F[X]` if and only if every prime `p ∣ η` satisfies `p ∣ orderOf a` and
`¬ p ∣ (Nat.card F - 1) / orderOf a`, and whenever `4 ∣ η`, `Nat.card F % 4 = 1`. -/
theorem irreducible_X_pow_sub_C_iff {F : Type*} [Field F] [Finite F]
    {η : ℕ} (hη : 2 ≤ η) {a : F} (ha : a ≠ 0) :
    Irreducible (X ^ η - C a) ↔
      (∀ p : ℕ, p.Prime → p ∣ η →
        p ∣ orderOf a ∧ ¬ p ∣ (Nat.card F - 1) / orderOf a) ∧
      (4 ∣ η → Nat.card F % 4 = 1) :=
  ⟨irreducible_X_pow_sub_C_mp hη ha, fun ⟨h1, h2⟩ ↦ irreducible_X_pow_sub_C_mpr hη ha h1 h2⟩

end MainTheorem

/-! ### 3. Boundary Cases and Coprimality with Field Cardinality -/

section BoundaryAndCoprime

/-- Over any field `F`, the degree-`1` binomial `X ^ 1 - C a` is irreducible. -/
theorem irreducible_X_pow_one_sub_C {F : Type*} [Field F] (a : F) :
    Irreducible (X ^ 1 - C a) := by
  simpa using Polynomial.irreducible_X_sub_C a

/-- Over any field `F`, the degree-`0` binomial `X ^ 0 - C a` is never irreducible. -/
theorem not_irreducible_X_pow_zero_sub_C {F : Type*} [Field F] (a : F) :
    ¬ Irreducible (X ^ 0 - C a) :=
  fun H ↦ ne_zero_of_irreducible_X_pow_sub_C H rfl

/-- Over any field `F`, `X ^ η - C 0` is never irreducible when `2 ≤ η`. -/
theorem not_irreducible_X_pow_sub_C_zero {F : Type*} [Field F] {η : ℕ} (hη : 2 ≤ η) :
    ¬ Irreducible (X ^ η - C (0 : F)) :=
  fun H ↦ ne_zero_of_irreducible_X_pow_sub_C' (by omega) H rfl

/-- **Lidl--Niederreiter's Binomial Irreducibility Theorem** for all `1 ≤ η`: at `η = 1`, both
sides hold unconditionally (`X - C a` is irreducible and both divisor hypotheses are vacuous). -/
theorem irreducible_X_pow_sub_C_iff_one_or_ge {F : Type*} [Field F] [Finite F]
    {η : ℕ} (hη : 1 ≤ η) {a : F} (ha : a ≠ 0) :
    Irreducible (X ^ η - C a) ↔
      (∀ p : ℕ, p.Prime → p ∣ η →
        p ∣ orderOf a ∧ ¬ p ∣ (Nat.card F - 1) / orderOf a) ∧
      (4 ∣ η → Nat.card F % 4 = 1) := by
  rcases eq_or_lt_of_le hη with rfl | h2
  · refine ⟨fun _ ↦ ⟨fun p hp hp1 ↦ absurd (Nat.dvd_one.mp hp1) hp.ne_one, fun h4 ↦ ?_⟩,
      fun _ ↦ irreducible_X_pow_one_sub_C a⟩
    exact absurd (Nat.dvd_one.mp h4) (by decide)
  · exact irreducible_X_pow_sub_C_iff h2 ha

/-- If `X ^ η - C a` is irreducible over a finite field `F`, then `η` is coprime to `Nat.card F`
(so `X ^ η - C a` cannot have degree divisible by the characteristic of `F`). -/
theorem coprime_natCard_of_irreducible_X_pow_sub_C {F : Type*} [Field F] [Finite F]
    {η : ℕ} {a : F} (H : Irreducible (X ^ η - C a)) :
    Nat.Coprime η (Nat.card F) := by
  have hη0 : η ≠ 0 := ne_zero_of_irreducible_X_pow_sub_C H
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hη0)) with rfl | hη2
  · exact Nat.coprime_one_left _
  · have ha : a ≠ 0 := ne_zero_of_irreducible_X_pow_sub_C' (by omega) H
    have hprimes := (irreducible_X_pow_sub_C_iff hη2 ha).mp H |>.1
    refine Nat.coprime_of_dvd fun p hp hpη hpf ↦ ?_
    have hp_ord : p ∣ orderOf a := (hprimes p hp hpη).1
    have hp_q1 : p ∣ Nat.card F - 1 := dvd_trans hp_ord (orderOf_dvd_natCard_sub_one ha)
    have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have h1 : p ∣ Nat.card F - (Nat.card F - 1) := Nat.dvd_sub hpf hp_q1
    rw [show Nat.card F - (Nat.card F - 1) = 1 by omega] at h1
    exact hp.not_dvd_one h1

end BoundaryAndCoprime

/-! ### 4. Concrete Prime-Field Positive and Sharpness Witnesses -/

section Witnesses

private theorem orderOf_neg_one_zmod_three : orderOf (-1 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  interval_cases m; decide

/-- Positive witness over `ZMod 3`: `X ^ 2 + 1 = X ^ 2 - C (-1)` is irreducible over `𝔽_3`
since `orderOf (-1 : ZMod 3) = 2` and `(3 - 1) / 2 = 1`. -/
theorem irreducible_X_sq_add_one_zmod_three :
    Irreducible (X ^ 2 + 1 : Polynomial (ZMod 3)) := by
  have hsub : (X ^ 2 + 1 : Polynomial (ZMod 3)) = X ^ 2 - C (-1 : ZMod 3) := by
    simp [sub_neg_eq_add]
  have ha0 : (-1 : ZMod 3) ≠ 0 := by decide
  rw [hsub]
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  convert (irreducible_X_pow_sub_C_iff (F := ZMod 3) (η := 2) (by decide)
    (a := (-1 : ZMod 3)) ha0).mpr ?_
  rw [Nat.card_zmod, orderOf_neg_one_zmod_three]
  refine ⟨fun p hp hp2 ↦ ?_, fun h4 ↦ absurd h4 (by decide)⟩
  have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  subst hp_eq
  decide

private theorem orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  interval_cases m <;> decide

/-- Sharpness witness over `ZMod 7`: `3` is a primitive root modulo `7` (`orderOf 3 = 6`, so
`(7 - 1) / 6 = 1`), hence every prime `p ∣ 4` satisfies `p ∣ orderOf 3` and
`¬ p ∣ (Nat.card (ZMod 7) - 1) / orderOf 3`, yet `X ^ 4 - C 3` is reducible over `𝔽_7` because
`7 % 4 = 3 ≠ 1`. -/
theorem forall_prime_dvd_four_and_not_irreducible_X_pow_four_sub_C_three_zmod_seven :
    (∀ p : ℕ, p.Prime → p ∣ 4 →
      p ∣ orderOf (3 : ZMod 7) ∧ ¬ p ∣ (Nat.card (ZMod 7) - 1) / orderOf (3 : ZMod 7)) ∧
      ¬ Irreducible (X ^ 4 - C (3 : ZMod 7)) := by
  have hprimes :
      ∀ p : ℕ, p.Prime → p ∣ 4 →
        p ∣ orderOf (3 : ZMod 7) ∧ ¬ p ∣ (Nat.card (ZMod 7) - 1) / orderOf (3 : ZMod 7) := by
    rw [Nat.card_zmod, orderOf_three_zmod_seven]
    intro p hp hp4
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n := 2) hp4)
    subst hp2
    decide
  refine ⟨hprimes, ?_⟩
  have hfac : -4 * (1 : ZMod 7) ^ 4 = (3 : ZMod 7) := by decide
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hnot := not_irreducible_of_eq_neg_four_mul_pow_four (F := ZMod 7) (η := 4)
    (by decide) dvd_rfl (a := (3 : ZMod 7)) (c := (1 : ZMod 7)) hfac
  convert hnot

private theorem orderOf_two_zmod_five : orderOf (2 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  interval_cases m <;> decide

/-- Positive quartic witness over `ZMod 5`: since `5 % 4 = 1` and `orderOf (2 : ZMod 5) = 4`,
`X ^ 4 - C 2` is irreducible over `𝔽_5`. -/
theorem irreducible_X_pow_four_sub_C_two_zmod_five :
    Irreducible (X ^ 4 - C (2 : ZMod 5)) := by
  have ha0 : (2 : ZMod 5) ≠ 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  convert (irreducible_X_pow_sub_C_iff (F := ZMod 5) (η := 4) (by decide)
    (a := (2 : ZMod 5)) ha0).mpr ?_
  rw [Nat.card_zmod, orderOf_two_zmod_five]
  refine ⟨fun p hp hp4 ↦ ?_, fun _ ↦ by decide⟩
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (n := 2) hp4)
  subst hp2
  decide

/-- Positive degree-`6` witness over `ZMod 7`: although `7 % 4 = 3`, `4 ∤ 6` and `3` has order `6`
in `(ZMod 7)ˣ`, so `X ^ 6 - C 3` is irreducible over `𝔽_7`. -/
theorem irreducible_X_pow_six_sub_C_three_zmod_seven :
    Irreducible (X ^ 6 - C (3 : ZMod 7)) := by
  have ha0 : (3 : ZMod 7) ≠ 0 := by decide
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  convert (irreducible_X_pow_sub_C_iff (F := ZMod 7) (η := 6) (by decide)
    (a := (3 : ZMod 7)) ha0).mpr ?_
  rw [Nat.card_zmod, orderOf_three_zmod_seven]
  refine ⟨fun p hp hp6 ↦ ?_, fun h4 ↦ absurd h4 (by decide)⟩
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hp6
  interval_cases p <;> simp_all [Nat.Prime]

end Witnesses

end PaperLib.FiniteField
