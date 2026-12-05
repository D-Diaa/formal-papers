/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.OrthogonalDesign.DifferenceFamily
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Xia–Xia–Seberry–Wu Four-Block Difference Families over Finite Fields

Formalizes the Xia–Xia–Seberry–Wu (2005) four-block difference family construction in
`ZMod ((q + 1) / 4)` for every prime power `q ≡ 3 [MOD 8]` via quadratic finite-field
extensions, proved strictly under standard Lean axioms.

## Main declarations

- `PaperLib.Finset.xxswBlock0`, `PaperLib.Finset.xxswBlock1`, `PaperLib.Finset.xxswBlock3`,
  `PaperLib.Finset.xxswFamily`, plus `_def` / `mem_*_iff` API.
- `PaperLib.Finset.xxswFamily_properties`, `PaperLib.Finset.exists_xxswDifferenceFamily`,
  `PaperLib.Finset.exists_xxswDifferenceFamily_three`,
  `PaperLib.Finset.exists_xxswDifferenceFamily_twentySeven`.
-/

public section

open scoped Matrix

namespace PaperLib

open _root_.Finset

namespace Finset

section

variable (F E : Type*) [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]

/-- First (skew) block `X₀` in `ZMod ((Fintype.card F + 1) / 4)`. -/
@[expose]
noncomputable def xxswBlock0 (ξ : Eˣ) : Finset (ZMod ((Fintype.card F + 1) / 4)) :=
  let q := Fintype.card F; let n := (q + 1) / 4; let z := ξ ^ (q - 1)
  ((_root_.Finset.range n).image (Nat.cast : ℕ → ZMod n)).filter fun j : ZMod n ↦
    j ≠ 0 ∧ quadraticChar F (Algebra.trace F E (((z ^ n : Eˣ) : E) *
      ((z ^ 4 : Eˣ) : E) ^ j.val)) = -1

/-- Repeated middle block `X₁ = X₂` in `ZMod ((Fintype.card F + 1) / 4)`. -/
@[expose]
noncomputable def xxswBlock1 (ξ : Eˣ) : Finset (ZMod ((Fintype.card F + 1) / 4)) :=
  let q := Fintype.card F; let n := (q + 1) / 4; let ζ := (ξ ^ (q - 1)) ^ 4
  ((_root_.Finset.range n).image (Nat.cast : ℕ → ZMod n)).filter fun j : ZMod n ↦
    quadraticChar F (Algebra.trace F E ((ξ : E) * (ζ : E) ^ j.val)) = -1

/-- Fourth (negation-closed) block `X₃` in `ZMod ((Fintype.card F + 1) / 4)`. -/
@[expose]
noncomputable def xxswBlock3 (ξ : Eˣ) : Finset (ZMod ((Fintype.card F + 1) / 4)) :=
  let q := Fintype.card F; let n := (q + 1) / 4; let ζ := (ξ ^ (q - 1)) ^ 4
  ((_root_.Finset.range n).image (Nat.cast : ℕ → ZMod n)).filter fun j : ZMod n ↦
    quadraticChar F (Algebra.trace F E ((ζ : E) ^ j.val)) = -1

/-- The Xia–Xia–Seberry–Wu four-block family `![X₀, X₁, X₁, X₃]`. -/
@[expose]
noncomputable def xxswFamily (ξ : Eˣ) : Fin 4 → Finset (ZMod ((Fintype.card F + 1) / 4)) :=
  ![xxswBlock0 F E ξ, xxswBlock1 F E ξ, xxswBlock1 F E ξ, xxswBlock3 F E ξ]

/-- Definitional unfolding of `PaperLib.Finset.xxswBlock0`. -/
lemma xxswBlock0_def (ξ : Eˣ) :
    xxswBlock0 F E ξ = ((_root_.Finset.range ((Fintype.card F + 1) / 4)).image
        (Nat.cast : ℕ → ZMod ((Fintype.card F + 1) / 4))).filter
      fun j : ZMod ((Fintype.card F + 1) / 4) ↦ j ≠ 0 ∧
        quadraticChar F (Algebra.trace F E
          ((((ξ ^ (Fintype.card F - 1)) ^ ((Fintype.card F + 1) / 4) : Eˣ) : E) *
            (((ξ ^ (Fintype.card F - 1)) ^ 4 : Eˣ) : E) ^ j.val)) = -1 := by rfl

/-- Definitional unfolding of `PaperLib.Finset.xxswBlock1`. -/
lemma xxswBlock1_def (ξ : Eˣ) :
    xxswBlock1 F E ξ = ((_root_.Finset.range ((Fintype.card F + 1) / 4)).image
        (Nat.cast : ℕ → ZMod ((Fintype.card F + 1) / 4))).filter
      fun j : ZMod ((Fintype.card F + 1) / 4) ↦ quadraticChar F (Algebra.trace F E
        ((ξ : E) * (((ξ ^ (Fintype.card F - 1)) ^ 4 : Eˣ) : E) ^ j.val)) = -1 := by rfl

/-- Definitional unfolding of `PaperLib.Finset.xxswBlock3`. -/
lemma xxswBlock3_def (ξ : Eˣ) :
    xxswBlock3 F E ξ = ((_root_.Finset.range ((Fintype.card F + 1) / 4)).image
        (Nat.cast : ℕ → ZMod ((Fintype.card F + 1) / 4))).filter
      fun j : ZMod ((Fintype.card F + 1) / 4) ↦ quadraticChar F (Algebra.trace F E
        ((((ξ ^ (Fintype.card F - 1)) ^ 4 : Eˣ) : E) ^ j.val)) = -1 := by rfl

/-- Definitional unfolding of `PaperLib.Finset.xxswFamily`. -/
lemma xxswFamily_def (ξ : Eˣ) :
    xxswFamily F E ξ =
      ![xxswBlock0 F E ξ, xxswBlock1 F E ξ, xxswBlock1 F E ξ, xxswBlock3 F E ξ] := by rfl

/-- Block `0` of `PaperLib.Finset.xxswFamily` is `PaperLib.Finset.xxswBlock0`. -/
@[simp] lemma xxswFamily_zero (ξ : Eˣ) : xxswFamily F E ξ 0 = xxswBlock0 F E ξ := by rfl

/-- Block `1` of `PaperLib.Finset.xxswFamily` is `PaperLib.Finset.xxswBlock1`. -/
@[simp] lemma xxswFamily_one (ξ : Eˣ) : xxswFamily F E ξ 1 = xxswBlock1 F E ξ := by rfl

/-- Block `2` of `PaperLib.Finset.xxswFamily` is `PaperLib.Finset.xxswBlock1`. -/
@[simp] lemma xxswFamily_two (ξ : Eˣ) : xxswFamily F E ξ 2 = xxswBlock1 F E ξ := by rfl

/-- Block `3` of `PaperLib.Finset.xxswFamily` is `PaperLib.Finset.xxswBlock3`. -/
@[simp] lemma xxswFamily_three (ξ : Eˣ) : xxswFamily F E ξ 3 = xxswBlock3 F E ξ := by rfl

/-- Membership characterization for `PaperLib.Finset.xxswBlock0`. -/
lemma mem_xxswBlock0_iff (ξ : Eˣ) [NeZero ((Fintype.card F + 1) / 4)]
    (j : ZMod ((Fintype.card F + 1) / 4)) :
    j ∈ xxswBlock0 F E ξ ↔ j ≠ 0 ∧ quadraticChar F (Algebra.trace F E
      ((((ξ ^ (Fintype.card F - 1)) ^ ((Fintype.card F + 1) / 4) : Eˣ) : E) *
        (((ξ ^ (Fintype.card F - 1)) ^ 4 : Eˣ) : E) ^ j.val)) = -1 := by
  rw [xxswBlock0_def]; simp only [mem_filter, mem_image, mem_range, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨j.val, _root_.ZMod.val_lt j, _root_.ZMod.natCast_zmod_val j⟩

/-- Membership characterization for `PaperLib.Finset.xxswBlock1`. -/
lemma mem_xxswBlock1_iff (ξ : Eˣ) [NeZero ((Fintype.card F + 1) / 4)]
    (j : ZMod ((Fintype.card F + 1) / 4)) :
    j ∈ xxswBlock1 F E ξ ↔ quadraticChar F (Algebra.trace F E
      ((ξ : E) * (((ξ ^ (Fintype.card F - 1)) ^ 4 : Eˣ) : E) ^ j.val)) = -1 := by
  rw [xxswBlock1_def]; simp only [mem_filter, mem_image, mem_range, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨j.val, _root_.ZMod.val_lt j, _root_.ZMod.natCast_zmod_val j⟩

/-- Membership characterization for `PaperLib.Finset.xxswBlock3`. -/
lemma mem_xxswBlock3_iff (ξ : Eˣ) [NeZero ((Fintype.card F + 1) / 4)]
    (j : ZMod ((Fintype.card F + 1) / 4)) :
    j ∈ xxswBlock3 F E ξ ↔ quadraticChar F (Algebra.trace F E
      ((((ξ ^ (Fintype.card F - 1)) ^ 4 : Eˣ) : E) ^ j.val)) = -1 := by
  rw [xxswBlock3_def]; simp only [mem_filter, mem_image, mem_range, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨j.val, _root_.ZMod.val_lt j, _root_.ZMod.natCast_zmod_val j⟩

end

section

private abbrev qZ (F : Type*) {E : Type*} [Fintype F] [Field E] (ξ : Eˣ) : Eˣ :=
  ξ ^ (Fintype.card F - 1)

private abbrev qZeta (F : Type*) {E : Type*} [Fintype F] [Field E] (ξ : Eˣ) : Eˣ := (qZ F ξ) ^ 4

private abbrev qU (F : Type*) {E : Type*} [Fintype F] [Field E] (ξ : Eˣ) : Eˣ :=
  (qZ F ξ) ^ ((Fintype.card F + 1) / 4)

private lemma ringChar_ne_two_of_mod_eight {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 8 = 3) : ringChar F ≠ 2 := fun h ↦ by
  have : CharP F 2 := ringChar.of_eq h; obtain ⟨k, _, hk⟩ := FiniteField.card F 2
  rcases Nat.exists_eq_succ_of_ne_zero k.ne_zero with ⟨m, hm⟩; rw [hm, pow_succ'] at hk; omega

private lemma two_ne_zero_of_mod_eight {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 8 = 3) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (ringChar_ne_two_of_mod_eight hq)

private lemma finite_of_finrank_two {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 2) : Finite E :=
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega); Module.finite_of_finite F

private lemma frobenius_add {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (x y : E) : (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  obtain ⟨p, hp⟩ := CharP.exists F; obtain ⟨k, hp', hk⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp'⟩
  have : CharP E p := (RingHom.charP_iff (algebraMap F E) (algebraMap F E).injective p).mp hp
  rw [hk, add_pow_char_pow]

private lemma algebraMap_trace_eq_add_pow {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hdim : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F := by
  have := finite_of_finrank_two hdim
  have h := FiniteField.algebraMap_trace_eq_sum_pow (K := F) (L := E) x
  rwa [hdim, sum_range_succ, sum_range_one, pow_zero, pow_one, pow_one,
    Nat.card_eq_fintype_card] at h

private lemma trace_frobenius {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 2) (x : E) :
    Algebra.trace F E (x ^ Fintype.card F) = Algebra.trace F E x := by
  have := finite_of_finrank_two hdim; let _ := Fintype.ofFinite E
  have hsq : (x ^ Fintype.card F) ^ Fintype.card F = x := by
    rw [← pow_mul, ← pow_two, ← hdim, ← Module.card_eq_pow_finrank]; exact FiniteField.pow_card x
  apply (algebraMap F E).injective
  rw [algebraMap_trace_eq_add_pow hdim, algebraMap_trace_eq_add_pow hdim, hsq, add_comm]

private lemma trace_eq_zero_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 2) (x : E) :
    Algebra.trace F E x = 0 ↔ x ^ Fintype.card F = -x := by
  rw [← (algebraMap F E).injective.eq_iff, map_zero, algebraMap_trace_eq_add_pow hdim,
    add_eq_zero_iff_neg_eq, eq_comm]

section

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
  (hdim : Module.finrank F E = 2) (hq : Fintype.card F % 8 = 3)
  {ξ : Eˣ} (hξ : ∀ x : Eˣ, x ∈ Subgroup.zpowers ξ)

include hdim hq hξ

private lemma orderOf_gen_eq :
    orderOf ξ = (Fintype.card F - 1) * (4 * ((Fintype.card F + 1) / 4)) := by
  have := finite_of_finrank_two hdim
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_units,
    Module.natCard_eq_pow_finrank (K := F) (V := E), hdim, Nat.card_eq_fintype_card,
    show 4 * ((Fintype.card F + 1) / 4) = Fintype.card F + 1 by omega]
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hsq : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
  zify [hq1, hsq]; ring

private lemma orderOf_z_eq : orderOf (qZ F ξ) = 4 * ((Fintype.card F + 1) / 4) := by
  have := finite_of_finrank_two hdim; rw [orderOf_pow, orderOf_gen_eq hdim hq hξ,
    Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]

private lemma orderOf_zeta_eq : orderOf (qZeta F ξ) = (Fintype.card F + 1) / 4 := by
  have := finite_of_finrank_two hdim; rw [orderOf_pow, orderOf_z_eq hdim hq hξ,
    Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]

private lemma orderOf_u_eq : orderOf (qU F ξ) = 4 := by
  have := finite_of_finrank_two hdim; rw [orderOf_pow, orderOf_z_eq hdim hq hξ,
    Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]

private lemma u_sq_eq_neg_one : (qU F ξ : E) ^ 2 = -1 := by
  have hu := orderOf_u_eq hdim hq hξ
  have hu4E : (qU F ξ : E) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hu2ne : (qU F ξ : E) ^ 2 ≠ 1 := fun h ↦ by
    have hd : 4 ∣ 2 := hu ▸ orderOf_dvd_of_pow_eq_one
      (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h))
    omega
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (show ((qU F ξ : E) ^ 2 - 1) *
    ((qU F ξ : E) ^ 2 + 1) = 0 by linear_combination hu4E)).resolve_left (sub_ne_zero.mpr hu2ne))

private lemma u_pow_card_eq_neg : (qU F ξ : E) ^ Fintype.card F = -(qU F ξ : E) := by
  have hu2 := u_sq_eq_neg_one hdim hq hξ
  have hu4 : (qU F ξ : E) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2, neg_one_sq]
  rw [show Fintype.card F = 4 * (Fintype.card F / 4) + 3 by omega, pow_add, pow_mul, hu4,
    one_pow, one_mul, show (3 : ℕ) = 2 + 1 by rfl, pow_add, hu2]; ring

private lemma z_pow_card_eq_inv : (qZ F ξ : E) ^ Fintype.card F = ((qZ F ξ)⁻¹ : E) := by
  have hzpow : qZ F ξ ^ (Fintype.card F + 1) = 1 := by
    rw [show Fintype.card F + 1 = 4 * ((Fintype.card F + 1) / 4) by omega,
      ← orderOf_z_eq hdim hq hξ, pow_orderOf_eq_one]
  exact_mod_cast congrArg Units.val
    (mul_right_cancel (b := qZ F ξ) (by rw [← pow_succ, hzpow, inv_mul_cancel]))

private lemma zeta_pow_card_eq_inv : (qZeta F ξ : E) ^ Fintype.card F = ((qZeta F ξ)⁻¹ : E) := by
  have h1 : (qZeta F ξ : E) ^ Fintype.card F = ((qZ F ξ : E) ^ Fintype.card F) ^ 4 := by
    simp only [qZeta, Units.val_pow_eq_pow_val, pow_right_comm]
  rw [h1, z_pow_card_eq_inv hdim hq hξ]; simp [qZeta, ← inv_pow]

private lemma zeta_pow_add_val (j k : ZMod ((Fintype.card F + 1) / 4)) :
    qZeta F ξ ^ (j + k).val = qZeta F ξ ^ j.val * qZeta F ξ ^ k.val := by
  have _ : NeZero ((Fintype.card F + 1) / 4) := ⟨by omega⟩
  have hζn : qZeta F ξ ^ ((Fintype.card F + 1) / 4) = 1 :=
    orderOf_zeta_eq hdim hq hξ ▸ pow_orderOf_eq_one (qZeta F ξ)
  rw [_root_.ZMod.val_add]; conv_rhs => rw [← pow_add,
    ← Nat.div_add_mod (j.val + k.val) ((Fintype.card F + 1) / 4), pow_add, pow_mul, hζn,
    one_pow, one_mul]

private lemma zeta_pow_add_val_E (j k : ZMod ((Fintype.card F + 1) / 4)) :
    (qZeta F ξ : E) ^ (j + k).val = (qZeta F ξ : E) ^ j.val * (qZeta F ξ : E) ^ k.val := by
  exact_mod_cast congrArg Units.val (zeta_pow_add_val hdim hq hξ j k)

private lemma zeta_pow_val_pow_card (j : ZMod ((Fintype.card F + 1) / 4)) :
    ((qZeta F ξ : E) ^ j.val) ^ Fintype.card F = (qZeta F ξ : E) ^ (-j).val := by
  have h1 := zeta_pow_add_val_E hdim hq hξ (-j) j
  rw [neg_add_cancel, _root_.ZMod.val_zero, pow_zero] at h1
  have hne : (qZeta F ξ : E) ^ j.val ≠ 0 := pow_ne_zero j.val (qZeta F ξ).ne_zero
  rw [← pow_mul, mul_comm, pow_mul, zeta_pow_card_eq_inv hdim hq hξ, inv_pow]
  exact (mul_right_cancel₀ hne (h1.symm.trans (inv_mul_cancel₀ hne).symm)).symm

private lemma eq_zero_of_zeta_pow_eq_neg {j : ZMod ((Fintype.card F + 1) / 4)}
    (heq : (qZeta F ξ : E) ^ j.val = (qZeta F ξ : E) ^ (-j).val) : j = 0 := by
  have _ : NeZero ((Fintype.card F + 1) / 4) := ⟨by omega⟩
  have hinv := zeta_pow_add_val_E hdim hq hξ j (-j)
  rw [add_neg_cancel, _root_.ZMod.val_zero, pow_zero] at hinv
  have hζ2 : (qZeta F ξ : E) ^ (2 * j.val) = 1 := by
    rw [two_mul, pow_add]; nth_rw 2 [heq]; exact hinv.symm
  have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext (by
    rw [Units.val_pow_eq_pow_val (qZeta F ξ), Units.val_one]; exact hζ2))
  rw [orderOf_zeta_eq hdim hq hξ] at hdvd
  have hdvdj := (Nat.coprime_two_right.mpr
    ⟨((Fintype.card F + 1) / 4) / 2, by omega⟩).dvd_of_dvd_mul_left hdvd
  exact _root_.ZMod.val_injective _
    ((Nat.eq_zero_of_dvd_of_lt hdvdj (_root_.ZMod.val_lt j)).trans _root_.ZMod.val_zero.symm)

private lemma trace_zeta_neg (j : ZMod ((Fintype.card F + 1) / 4)) :
    Algebra.trace F E ((qZeta F ξ : E) ^ (-j).val) =
      Algebra.trace F E ((qZeta F ξ : E) ^ j.val) := by
  rw [← zeta_pow_val_pow_card hdim hq hξ j, trace_frobenius hdim]

private lemma trace_u_zeta_neg (j : ZMod ((Fintype.card F + 1) / 4)) :
    Algebra.trace F E ((qU F ξ : E) * (qZeta F ξ : E) ^ (-j).val) =
      -Algebra.trace F E ((qU F ξ : E) * (qZeta F ξ : E) ^ j.val) := by
  apply (algebraMap F E).injective
  rw [map_neg, algebraMap_trace_eq_add_pow hdim, algebraMap_trace_eq_add_pow hdim, mul_pow,
    mul_pow, u_pow_card_eq_neg hdim hq hξ, zeta_pow_val_pow_card hdim hq hξ j,
    zeta_pow_val_pow_card hdim hq hξ (-j), neg_neg]; ring

private lemma trace_u_zeta_ne_zero (j : ZMod ((Fintype.card F + 1) / 4)) (hj : j ≠ 0) :
    Algebra.trace F E ((qU F ξ : E) * (qZeta F ξ : E) ^ j.val) ≠ 0 := fun hzero ↦ by
  rw [trace_eq_zero_iff hdim, mul_pow, u_pow_card_eq_neg hdim hq hξ,
    zeta_pow_val_pow_card hdim hq hξ j] at hzero
  exact hj (eq_zero_of_zeta_pow_eq_neg hdim hq hξ (mul_left_cancel₀
    (neg_ne_zero.mpr (qU F ξ).ne_zero) (by linear_combination -hzero)))

private lemma trace_zeta_ne_zero (j : ZMod ((Fintype.card F + 1) / 4)) :
    Algebra.trace F E ((qZeta F ξ : E) ^ j.val) ≠ 0 := fun hzero ↦ by
  rw [trace_eq_zero_iff hdim, zeta_pow_val_pow_card hdim hq hξ] at hzero
  have hinv := zeta_pow_add_val_E hdim hq hξ j (-j)
  rw [add_neg_cancel, _root_.ZMod.val_zero, pow_zero, hzero, mul_neg, ← sq] at hinv
  have hζn : ((qZeta F ξ : E) ^ j.val) ^ ((Fintype.card F + 1) / 4) = 1 := by
    have h1 := orderOf_zeta_eq hdim hq hξ ▸ pow_orderOf_eq_one (qZeta F ξ)
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (show
      (qZeta F ξ ^ j.val) ^ ((Fintype.card F + 1) / 4) = 1 by
      rw [← pow_mul, mul_comm, pow_mul, h1, one_pow])
  have h1neg1 : (1 : E) = -1 := calc
    (1 : E) = (((qZeta F ξ : E) ^ j.val) ^ ((Fintype.card F + 1) / 4)) ^ 2 := by rw [hζn, one_pow]
    _ = (((qZeta F ξ : E) ^ j.val) ^ 2) ^ ((Fintype.card F + 1) / 4) := pow_right_comm _ _ 2
    _ = -1 := by
        rw [show ((qZeta F ξ : E) ^ j.val) ^ 2 = -1 by linear_combination hinv,
          Odd.neg_one_pow ⟨((Fintype.card F + 1) / 4) / 2, by omega⟩]
  exact two_ne_zero_of_mod_eight hq ((algebraMap F E).injective (by
    simpa only [map_ofNat, map_zero] using (show (2 : E) = 0 by linear_combination h1neg1)))

private lemma trace_xi_zeta_ne_zero (j : ZMod ((Fintype.card F + 1) / 4)) :
    Algebra.trace F E ((ξ : E) * (qZeta F ξ : E) ^ j.val) ≠ 0 := fun hzero ↦ by
  let n := (Fintype.card F + 1) / 4; let x : Eˣ := ξ * qZeta F ξ ^ j.val
  have hxE : (x : E) ^ Fintype.card F = -(x : E) := by
    simpa [x, Units.val_pow_eq_pow_val] using (trace_eq_zero_iff hdim _).mp hzero
  have hx1 : x ^ (Fintype.card F - 1) = -1 := Units.ext <| mul_right_cancel₀ x.ne_zero (by
    rw [Units.val_pow_eq_pow_val, ← pow_succ, show Fintype.card F - 1 + 1 = Fintype.card F by omega,
      hxE, Units.val_neg, Units.val_one, neg_one_mul])
  have hζ1 : qZeta F ξ ^ n = 1 := by
    have h1 := pow_orderOf_eq_one (qZeta F ξ); rwa [orderOf_zeta_eq hdim hq hξ] at h1
  have hdvd := orderOf_dvd_of_pow_eq_one (show ξ ^ ((Fintype.card F - 1) * (2 * n)) = 1 by
    have hxhalf : x ^ ((Fintype.card F - 1) * (2 * n)) = 1 := by
      rw [pow_mul, hx1, mul_comm 2 n, pow_mul, pow_right_comm (-1 : Eˣ) _ 2, neg_one_sq, one_pow]
    have hζhalf : (qZeta F ξ ^ j.val) ^ ((Fintype.card F - 1) * (2 * n)) = 1 := by
      rw [← pow_mul (qZeta F ξ), show j.val * ((Fintype.card F - 1) * (2 * n)) =
        n * (j.val * (Fintype.card F - 1) * 2) by ring, pow_mul (qZeta F ξ), hζ1, one_pow]
    simpa [x, mul_pow, hζhalf] using hxhalf)
  rw [orderOf_gen_eq hdim hq hξ] at hdvd
  exact absurd (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd)
    (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))

private lemma zpowers_z_bijective :
    Function.Bijective (fun p : Fin 4 × ZMod ((Fintype.card F + 1) / 4) ↦
      (⟨qU F ξ ^ p.1.val * qZeta F ξ ^ p.2.val, Subgroup.mul_mem _
        (Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _)
        (Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _)⟩ :
          Subgroup.zpowers (qZ F ξ))) := by
  have := finite_of_finrank_two hdim; classical
  let _ := Fintype.ofFinite E; have _ : NeZero ((Fintype.card F + 1) / 4) := ⟨by omega⟩
  have hζn : qZeta F ξ ^ ((Fintype.card F + 1) / 4) = 1 :=
    orderOf_zeta_eq hdim hq hξ ▸ pow_orderOf_eq_one (qZeta F ξ)
  have hu_n : orderOf (qU F ξ ^ ((Fintype.card F + 1) / 4)) = 4 := by
    have hcop : Nat.Coprime (orderOf (qU F ξ)) ((Fintype.card F + 1) / 4) := by
      rw [orderOf_u_eq hdim hq hξ, Nat.coprime_comm]
      exact (show Odd ((Fintype.card F + 1) / 4) from
        ⟨((Fintype.card F + 1) / 4) / 2, by omega⟩).coprime_two_right.pow_right 2
    rw [hcop.orderOf_pow, orderOf_u_eq hdim hq hξ]
  have hpow_inj (g : Eˣ) {o a b : ℕ} (ho : orderOf g = o) (ha : a < o) (hb : b < o)
      (hab : g ^ a = g ^ b) : a = b := by
    wlog hle : a ≤ b generalizing a b; · exact (this hb ha hab.symm (le_of_not_ge hle)).symm
    have hd := ho ▸ orderOf_dvd_of_pow_eq_one (mul_left_cancel (a := g ^ a)
      (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hab]))
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
    have h1 : qU F ξ ^ r₁.val * qZeta F ξ ^ j₁.val =
        qU F ξ ^ r₂.val * qZeta F ξ ^ j₂.val := congrArg Subtype.val heq
    have hpow := congrArg (· ^ ((Fintype.card F + 1) / 4)) h1
    simp only [mul_pow, pow_right_comm (qZeta F ξ) _ ((Fintype.card F + 1) / 4), hζn, one_pow,
      mul_one, pow_right_comm (qU F ξ) _ ((Fintype.card F + 1) / 4)] at hpow
    have hr : r₁ = r₂ := _root_.Fin.ext (hpow_inj _ hu_n r₁.isLt r₂.isLt hpow); subst hr
    exact Prod.ext rfl (_root_.ZMod.val_injective ((Fintype.card F + 1) / 4) (hpow_inj _
      (orderOf_zeta_eq hdim hq hξ) (_root_.ZMod.val_lt j₁) (_root_.ZMod.val_lt j₂)
      (mul_left_cancel h1)))
  · rw [Fintype.card_prod, Fintype.card_fin, _root_.ZMod.card, Fintype.card_zpowers,
      orderOf_z_eq hdim hq hξ]

private lemma z_eq_u_pow_mul_zeta_pow : ∃ (r₀ : Fin 4) (m : ZMod ((Fintype.card F + 1) / 4)),
    qZ F ξ = qU F ξ ^ r₀.val * qZeta F ξ ^ m.val ∧ (r₀.val = 1 ∨ r₀.val = 3) := by
  obtain ⟨⟨r₀, m⟩, hm⟩ := (zpowers_z_bijective hdim hq hξ).2 ⟨qZ F ξ, Subgroup.mem_zpowers _⟩
  have hzeq : qZ F ξ = qU F ξ ^ r₀.val * qZeta F ξ ^ m.val := (congrArg Subtype.val hm).symm
  refine ⟨r₀, m, hzeq, ?_⟩; let n := (Fintype.card F + 1) / 4
  have hζn : qZeta F ξ ^ n = 1 := by
    have h1 := pow_orderOf_eq_one (qZeta F ξ); rwa [orderOf_zeta_eq hdim hq hξ] at h1
  have hu4 : qU F ξ ^ 4 = 1 := orderOf_u_eq hdim hq hξ ▸ pow_orderOf_eq_one (qU F ξ)
  have hcontr : (qU F ξ ^ r₀.val) ^ 2 ≠ 1 := fun hsq ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (show qZ F ξ ^ (2 * n) = 1 by
      rw [hzeq, mul_pow, show 2 * n = n * 2 by ring, pow_mul (qU F ξ ^ r₀.val) n 2,
        pow_right_comm (qU F ξ ^ r₀.val) n 2, hsq, one_pow, one_mul,
        pow_right_comm (qZeta F ξ) m.val (n * 2), pow_mul, hζn, one_pow, one_pow])
    rw [orderOf_z_eq hdim hq hξ] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
  have hne0 : r₀.val ≠ 0 := fun h0 ↦ hcontr (by rw [h0, pow_zero, one_pow])
  have hne2 : r₀.val ≠ 2 := fun h2 ↦ hcontr (by rw [h2, ← pow_mul, hu4])
  have hlt := r₀.isLt; omega

private lemma sum_zpowers_blocks_eq_zero [Fintype E] [DecidableEq E] (f : E → ℤ)
    (hf_unit : ∀ (c : Fˣ) (w : E), f (algebraMap F E (c : F) * w) = f w)
    (hsum : ∑ x : Eˣ, f (x : E) = 0) :
    (∑ w : Subgroup.zpowers (qZ F ξ), f (w.1 : E)) +
      ∑ w : Subgroup.zpowers (qZ F ξ), f ((ξ : E) * (w.1 : E)) = 0 := by
  classical
  let n := (Fintype.card F + 1) / 4; let mapU : Fˣ →* Eˣ := Units.map (algebraMap F E : F →* E)
  have hneg1_mem : (-1 : Eˣ) ∈ Subgroup.zpowers (qZ F ξ) :=
    (Units.ext (by rw [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val,
      u_sq_eq_neg_one hdim hq hξ]) : (-1 : Eˣ) = qU F ξ ^ 2) ▸
      Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _
  let φ : Fˣ × (Fin 2 × Subgroup.zpowers (qZ F ξ)) → Eˣ := fun p ↦
    mapU p.1 * (if p.2.1 = 0 then 1 else ξ) * p.2.2.1
  let τ : Fˣ × (Fin 2 × Subgroup.zpowers (qZ F ξ)) →
      Fˣ × (Fin 2 × Subgroup.zpowers (qZ F ξ)) := fun p ↦
    (-p.1, p.2.1, ⟨-p.2.2.1, (show -p.2.2.1 = (-1 : Eˣ) * p.2.2.1 by simp) ▸
      Subgroup.mul_mem _ hneg1_mem p.2.2.2⟩)
  have hτ_ne (p) : τ p ≠ p := fun h ↦ mul_ne_zero (two_ne_zero_of_mod_eight hq) p.1.ne_zero
    (by have hc : -(p.1 : F) = (p.1 : F) := congrArg Units.val (congrArg Prod.fst h)
        linear_combination -hc)
  have hw_pow : ∀ w ∈ Subgroup.zpowers (qZ F ξ), w ^ (Fintype.card F + 1) = 1 := by
    have hzpow : qZ F ξ ^ (Fintype.card F + 1) = 1 := by
      rw [show Fintype.card F + 1 = 4 * n by omega, ← orderOf_z_eq hdim hq hξ, pow_orderOf_eq_one]
    rintro w ⟨k, rfl⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm k _, zpow_mul, zpow_natCast, hzpow, one_zpow]
  have hc_pow (c : Fˣ) : mapU c ^ (Fintype.card F + 1) = mapU (c ^ 2) := Units.ext (by
    dsimp only [mapU]; rw [Units.val_pow_eq_pow_val, pow_succ, Units.coe_map, MonoidHom.coe_ofClass,
      ← map_pow, FiniteField.pow_card, ← map_mul, ← pow_two]; simp)
  have hξ_not_sq (a : Fˣ) : ξ ^ (Fintype.card F + 1) ≠ mapU (a ^ 2) := fun ha ↦ by
    have ha_ord : (a ^ 2) ^ ((Fintype.card F - 1) / 2) = 1 := by
      rw [← pow_mul, show 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 by omega,
        ← Fintype.card_units (α := F), pow_card_eq_one]
    have hhalf := congrArg (· ^ ((Fintype.card F - 1) / 2)) ha
    rw [← map_pow, ha_ord, map_one, ← pow_mul] at hhalf
    have hdvd := orderOf_dvd_of_pow_eq_one hhalf
    rw [orderOf_gen_eq hdim hq hξ, show (Fintype.card F + 1) * ((Fintype.card F - 1) / 2) =
      (Fintype.card F - 1) * (2 * n) by
        have : Fintype.card F + 1 = 4 * n := by omega
        have : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 := by omega
        zify; nlinarith] at hdvd
    exact absurd (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd)
      (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
  have hφ_τ (p) : φ (τ p) = φ p := by
    rcases p with ⟨c, b, w⟩; exact Units.ext (by simp [φ, τ, mapU])
  have hφ_eq_iff (p₁ p₂) : φ p₁ = φ p₂ ↔ p₂ = p₁ ∨ p₂ = τ p₁ := by
    refine ⟨?_, fun h ↦ by rcases h with rfl | rfl; exacts [rfl, (hφ_τ _).symm]⟩
    rcases p₁ with ⟨c₁, b₁, w₁⟩; rcases p₂ with ⟨c₂, b₂, w₂⟩; intro heq
    have hpow := congrArg (· ^ (Fintype.card F + 1)) heq
    simp only [φ, mul_pow, hc_pow, hw_pow _ w₁.2, hw_pow _ w₂.2, mul_one] at hpow
    have hb : b₁ = b₂ := by
      by_contra hne; fin_cases b₁ <;> fin_cases b₂ <;> first | exact absurd rfl hne |
        exact hξ_not_sq (c₁ * c₂⁻¹) (mul_right_cancel (b := mapU (c₂ ^ 2)) (by
          simpa [← map_mul, ← mul_pow, mul_comm] using hpow.symm)) |
        exact hξ_not_sq (c₂ * c₁⁻¹) (mul_right_cancel (b := mapU (c₁ ^ 2)) (by
          simpa [← map_mul, ← mul_pow, mul_comm] using hpow))
    subst hb
    have hcw : mapU (c₁ * c₂⁻¹) = w₂.1 * w₁.1⁻¹ := by
      rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_right_comm w₂.1 w₁.1⁻¹,
        eq_mul_inv_iff_mul_eq, mul_comm w₂.1]
      exact mul_right_cancel (b := if b₁ = 0 then 1 else ξ)
        (by rw [mul_right_comm _ w₁.1, mul_right_comm _ w₂.1]; exact heq)
    have hsq1 := hw_pow _ (hcw ▸ Subgroup.mul_mem _ w₂.2 (Subgroup.inv_mem _ w₁.2))
    rw [hc_pow, ← map_one mapU] at hsq1
    have hcsq : ((c₁ * c₂⁻¹ : Fˣ) : F) ^ 2 = 1 := by
      have hinj : Function.Injective mapU :=
        fun _ _ h ↦ Units.ext ((algebraMap F E).injective (congrArg Units.val h))
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hinj hsq1)
    rcases sq_eq_one_iff.mp hcsq with h1 | hm1
    · have hc12 : c₁ = c₂ := mul_inv_eq_one.mp (Units.ext h1)
      exact Or.inl (Prod.ext hc12.symm (Prod.ext rfl (Subtype.ext (mul_right_cancel (b := w₁.1⁻¹)
        (by rw [← hcw, hc12, mul_inv_cancel, map_one, mul_inv_cancel])))))
    · have hc1c2 : c₁ * c₂⁻¹ = -1 := Units.ext hm1
      have hc2 : c₂ = -c₁ := mul_right_cancel (b := c₂⁻¹) (by
        rw [neg_mul, mul_inv_cancel]; exact Units.ext (by
          have := congrArg Units.val hc1c2; simpa [← neg_eq_iff_eq_neg] using this.symm))
      exact Or.inr (Prod.ext hc2 (Prod.ext rfl (Subtype.ext (by
        dsimp [τ]; apply mul_right_cancel (b := w₁.1⁻¹)
        rw [← hcw, hc1c2]; apply Units.ext; simp [mapU]))))
  have hI_card (p₀) : #(univ.filter fun p ↦ φ p = φ p₀) = 2 := by
    rw [show (univ.filter fun p ↦ φ p = φ p₀) = {p₀, τ p₀} from by
      ext p; simp [eq_comm (a := φ p), hφ_eq_iff p₀ p], card_pair (hτ_ne p₀).symm]
  have himg_eq : univ.image φ = (univ : Finset Eˣ) := eq_univ_of_card _ (by
    have hq1 : 1 ≤ Fintype.card F := by omega
    have hsq : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have h2img : 2 * #(univ.image φ) = 2 * Fintype.card Eˣ := calc
      2 * #(univ.image φ) = ∑ _ ∈ univ.image φ, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ y ∈ univ.image φ, #(univ.filter fun p ↦ φ p = y) :=
          sum_congr rfl fun y hy ↦ by
            rcases mem_image.mp hy with ⟨p₀, _, rfl⟩; exact (hI_card p₀).symm
      _ = Fintype.card (Fˣ × (Fin 2 × Subgroup.zpowers (qZ F ξ))) := by
          rw [← card_univ]; exact (card_eq_sum_card_fiberwise (f := φ) (s := univ)
            (t := univ.image φ) fun p _ ↦ mem_image_of_mem φ (mem_univ p)).symm
      _ = 2 * Fintype.card Eˣ := by
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_zpowers,
            orderOf_z_eq hdim hq hξ, Fintype.card_units, Fintype.card_units,
            Module.card_eq_pow_finrank (K := F) (V := E), hdim,
            show 4 * n = Fintype.card F + 1 by omega]
          zify [hq1, hsq]; ring
    omega)
  have hphi : ∑ p, f ((φ p : Eˣ) : E) = 0 := by
    rw [← sum_fiberwise (s := univ) φ (fun p ↦ f ((φ p : Eˣ) : E))]
    have hs (y : Eˣ) : ∑ p ∈ univ.filter (fun p ↦ φ p = y), f ((φ p : Eˣ) : E) = 2 * f (y : E) := by
      rcases mem_image.mp (himg_eq ▸ mem_univ y) with ⟨p₀, _, rfl⟩
      rw [sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2], sum_const, hI_card p₀,
        nsmul_eq_mul]; norm_cast
    simp_rw [hs, ← mul_sum, hsum, mul_zero]
  have hsplit : ∑ p, f ((φ p : Eˣ) : E) = (Fintype.card Fˣ : ℤ) *
      ((∑ w : Subgroup.zpowers (qZ F ξ), f (w.1 : E)) +
        ∑ w : Subgroup.zpowers (qZ F ξ), f ((ξ : E) * (w.1 : E))) := by
    rw [Fintype.sum_prod_type]
    have hconst (c : Fˣ) : ∑ q' : Fin 2 × Subgroup.zpowers (qZ F ξ), f ((φ (c, q') : Eˣ) : E) =
        (∑ w : Subgroup.zpowers (qZ F ξ), f (w.1 : E)) +
          ∑ w : Subgroup.zpowers (qZ F ξ), f ((ξ : E) * (w.1 : E)) := by
      rw [Fintype.sum_prod_type, _root_.Fin.sum_univ_two]
      congr 1 <;> refine sum_congr rfl fun w _ ↦ ?_
      · rw [show ((φ (c, 0, w) : Eˣ) : E) = algebraMap F E (c : F) * (w.1 : E) by simp [φ, mapU],
          hf_unit]
      · rw [show ((φ (c, 1, w) : Eˣ) : E) = algebraMap F E (c : F) * ((ξ : E) * (w.1 : E)) by
          simp [φ, mapU, mul_assoc], hf_unit]
    rw [sum_congr rfl fun c _ ↦ hconst c, sum_const, card_univ, nsmul_eq_mul]
  exact (mul_eq_zero.mp (hsplit.symm.trans hphi)).resolve_left (by rw [Fintype.card_units]; omega)

end

section

variable {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
  (hdim : Module.finrank F E = 2) (hq : Fintype.card F % 8 = 3)
  {ξ : Eˣ} (hξ : ∀ x : Eˣ, x ∈ Subgroup.zpowers ξ)

include hdim hq hξ

private lemma quadraticChar_two_eq_neg_one : quadraticChar F (2 : F) = -1 := by
  have h2F := two_ne_zero_of_mod_eight hq; have hrc := ringChar_ne_two_of_mod_eight hq
  rw [quadraticChar_neg_one_iff_not_isSquare]; intro hsq
  have hpowE : (2 : E) ^ (Fintype.card F / 2) = 1 := by
    simpa only [map_pow, map_ofNat, map_one] using
      congrArg (algebraMap F E) ((FiniteField.isSquare_iff hrc h2F).mp hsq)
  have hu2 := u_sq_eq_neg_one hdim hq hξ
  have hu4 : (qU F ξ : E) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2, neg_one_sq]
  have hupow : (qU F ξ : E) ^ (Fintype.card F / 2) = (qU F ξ : E) := by
    rw [show Fintype.card F / 2 = 4 * (Fintype.card F / 8) + 1 by omega,
      pow_add, pow_mul, hu4, one_pow, one_mul, pow_one]
  have h1u2 : (1 + (qU F ξ : E)) ^ 2 = 2 * (qU F ξ : E) := by linear_combination hu2
  have hlhs : (qU F ξ : E) * (1 + (qU F ξ : E)) = 1 - (qU F ξ : E) := calc
    (qU F ξ : E) * (1 + (qU F ξ : E))
      = (2 * (qU F ξ : E)) ^ (Fintype.card F / 2) * (1 + (qU F ξ : E)) := by
        rw [mul_pow, hpowE, one_mul, hupow]
    _ = (1 + (qU F ξ : E)) ^ (2 * (Fintype.card F / 2) + 1) := by rw [pow_succ, ← h1u2, ← pow_mul]
    _ = 1 - (qU F ξ : E) := by
        rw [show 2 * (Fintype.card F / 2) + 1 = Fintype.card F by omega, frobenius_add, one_pow,
          u_pow_card_eq_neg hdim hq hξ, sub_eq_add_neg]
  have h2E : (2 : E) ≠ 0 := fun h ↦
    h2F ((algebraMap F E).injective (by simpa only [map_ofNat, map_zero] using h))
  have h1u0 : 1 + (qU F ξ : E) ≠ 0 := fun h ↦ by
    have h0 := congrArg (· ^ 2) h; rw [h1u2, zero_pow two_ne_zero] at h0
    exact mul_ne_zero h2E (qU F ξ).ne_zero h0
  exact h2E ((mul_eq_zero.mp (show 2 * ((qU F ξ : E) * (1 + (qU F ξ : E))) = 0 by
    linear_combination hlhs + hu2)).resolve_right (mul_ne_zero (qU F ξ).ne_zero h1u0))

private lemma quadraticChar_neg_trace_u_zeta (j : ZMod ((Fintype.card F + 1) / 4)) :
    quadraticChar F (Algebra.trace F E ((qU F ξ : E) * (qZeta F ξ : E) ^ (-j).val)) =
      -quadraticChar F (Algebra.trace F E ((qU F ξ : E) * (qZeta F ξ : E) ^ j.val)) := by
  have hqneg := FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_three (by omega :
    Fintype.card F % 4 = 3)
  rw [trace_u_zeta_neg hdim hq hξ j, neg_eq_neg_one_mul, map_mul, hqneg, neg_one_mul]

private lemma isSkewDiffSubset_xxswBlock0 : IsSkewDiffSubset (xxswBlock0 F E ξ) := by
  have _ : NeZero ((Fintype.card F + 1) / 4) := ⟨by omega⟩
  rw [isSkewDiffSubset_iff]
  refine ⟨fun h ↦ ((mem_xxswBlock0_iff F E ξ 0).mp h).1 rfl, fun j hj hneg ↦ ?_⟩
  rw [mem_xxswBlock0_iff] at hj hneg
  rw [quadraticChar_neg_trace_u_zeta hdim hq hξ j, hj.2] at hneg; omega

private lemma card_xxswBlock0 : #(xxswBlock0 F E ξ) = ((Fintype.card F + 1) / 4 - 1) / 2 := by
  have _ : NeZero ((Fintype.card F + 1) / 4) := ⟨by omega⟩
  set X₀ := xxswBlock0 F E ξ; have hskew := isSkewDiffSubset_xxswBlock0 hdim hq hξ
  have hunion : X₀ ∪ X₀.image (-·) =
      (_root_.Finset.univ : Finset (ZMod ((Fintype.card F + 1) / 4))).erase 0 := by
    refine Subset.antisymm hskew.union_image_neg_subset_erase_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := (mem_erase.mp hj).1
    rcases quadraticChar_dichotomy (trace_u_zeta_ne_zero hdim hq hξ j hj0) with h1 | hm1
    · exact mem_union_right _ (mem_image.mpr ⟨-j, (mem_xxswBlock0_iff F E ξ (-j)).mpr
        ⟨neg_ne_zero.mpr hj0, by rw [quadraticChar_neg_trace_u_zeta hdim hq hξ j, h1]⟩, neg_neg j⟩)
    · exact mem_union_left _ ((mem_xxswBlock0_iff F E ξ j).mpr ⟨hj0, hm1⟩)
  have hcard := congrArg _root_.Finset.card hunion
  rw [card_union_of_disjoint hskew.disjoint_image_neg, card_image_of_injective X₀ neg_injective,
    card_erase_of_mem (mem_univ 0), card_univ, _root_.ZMod.card, ← two_mul] at hcard
  dsimp only [X₀] at hcard ⊢; omega

omit hdim hq hξ in
private lemma signedIndicatorVec_eq_char_at {G F' : Type*} [Field F'] [Fintype F'] [DecidableEq F']
    [DecidableEq G] {X : Finset G} {x : F'} (hx : x ≠ 0) {j : G}
    (hmem : j ∈ X ↔ quadraticChar F' x = -1) :
    signedIndicatorVec X j = quadraticChar F' x := by
  rcases quadraticChar_dichotomy hx with h1 | hm1
  · rw [signedIndicatorVec_apply, ite_eq_right_iff.mpr fun hj ↦ by have := hmem.mp hj; omega, h1]
  · rw [signedIndicatorVec_apply, ite_eq_left_iff.mpr fun hj ↦ absurd (hmem.mpr hm1) hj, hm1]

private lemma sum_f_units_eq_zero [Fintype E] [DecidableEq E]
    (d : ZMod ((Fintype.card F + 1) / 4)) (hd : d ≠ 0) :
    ∑ x : Eˣ, quadraticChar F (Algebra.trace F E (x : E)) *
        quadraticChar F (Algebra.trace F E ((x : E) * (qZeta F ξ : E) ^ d.val)) = 0 := by
  let f : E → ℤ := fun w ↦ quadraticChar F (Algebra.trace F E w) *
    quadraticChar F (Algebra.trace F E (w * (qZeta F ξ : E) ^ d.val))
  let Φ : E → F × F := fun w ↦
    (Algebra.trace F E w, Algebra.trace F E (w * (qZeta F ξ : E) ^ d.val))
  have hinj : Function.Injective Φ := fun x y hxy ↦ by
    have h1 : Algebra.trace F E (x - y) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
    have h2 : Algebra.trace F E ((x - y) * (qZeta F ξ : E) ^ d.val) = 0 := by
      rw [sub_mul, map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
    rw [trace_eq_zero_iff hdim] at h1 h2
    have h3 : (x - y) * ((qZeta F ξ : E) ^ d.val - (qZeta F ξ : E) ^ (-d).val) = 0 := by
      rw [mul_pow, h1, zeta_pow_val_pow_card hdim hq hξ d] at h2; linear_combination h2
    exact (mul_eq_zero.mp h3).elim sub_eq_zero.mp fun hζ0 ↦
      absurd (eq_zero_of_zeta_pow_eq_neg hdim hq hξ (sub_eq_zero.mp hζ0)) hd
  have hbij : Function.Bijective Φ := (Fintype.bijective_iff_injective_and_card Φ).mpr
    ⟨hinj, by rw [Module.card_eq_pow_finrank (K := F) (V := E), hdim, pow_two, Fintype.card_prod]⟩
  have hsumE : ∑ w : E, f w = 0 := by
    rw [Fintype.sum_bijective Φ hbij _ (fun p : F × F ↦ quadraticChar F p.1 * quadraticChar F p.2)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [← mul_sum, ← sum_mul, quadraticChar_sum_zero (ringChar_ne_two_of_mod_eight hq),
      mul_zero]
  have hsumU : ∑ x : Eˣ, f (x : E) = ∑ w ∈ (univ : Finset E).erase 0, f w :=
    sum_bij (fun x _ ↦ (x : E)) (fun x _ ↦ mem_erase.mpr ⟨x.ne_zero, mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun w hw ↦ ⟨Units.mk0 w (mem_erase.mp hw).1, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hf0 : f 0 = 0 := by simp [f]
  have hadd := add_sum_erase (univ : Finset E) f (mem_univ 0)
  rw [hsumU]; omega

private lemma autocorr_sum_eq_zero [NeZero ((Fintype.card F + 1) / 4)]
    (d : ZMod ((Fintype.card F + 1) / 4)) (hd : d ≠ 0) :
    (∑ j : ZMod ((Fintype.card F + 1) / 4), signedIndicatorVec (xxswBlock0 F E ξ) j *
        signedIndicatorVec (xxswBlock0 F E ξ) (j + d)) +
      2 * (∑ j : ZMod ((Fintype.card F + 1) / 4), signedIndicatorVec (xxswBlock1 F E ξ) j *
        signedIndicatorVec (xxswBlock1 F E ξ) (j + d)) +
      (∑ j : ZMod ((Fintype.card F + 1) / 4), signedIndicatorVec (xxswBlock3 F E ξ) j *
        signedIndicatorVec (xxswBlock3 F E ξ) (j + d)) = 0 := by
  have := finite_of_finrank_two hdim; classical
  let _ := Fintype.ofFinite E; let n := (Fintype.card F + 1) / 4
  let f : E → ℤ := fun w ↦ quadraticChar F (Algebra.trace F E w) *
    quadraticChar F (Algebra.trace F E (w * (qZeta F ξ : E) ^ d.val))
  have hqneg := FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_three (by omega :
    Fintype.card F % 4 = 3)
  have hqcneg (a : F) : quadraticChar F (-a) = -quadraticChar F a := by
    rw [neg_eq_neg_one_mul, map_mul, hqneg, neg_one_mul]
  have hf_neg (w : E) : f (-w) = f w := by simp only [f, neg_mul, map_neg, hqcneg, mul_neg, neg_neg]
  have hf_unit (c : Fˣ) (w : E) : f (algebraMap F E (c : F) * w) = f w := by
    have htr (v : E) : Algebra.trace F E (algebraMap F E (c : F) * v) =
        (c : F) * Algebra.trace F E v := by
      simpa [Algebra.smul_def] using (Algebra.trace F E).map_smul (c : F) v
    calc f (algebraMap F E (c : F) * w)
        = quadraticChar F (c : F) ^ 2 * f w := by simp only [f, mul_assoc, htr, map_mul]; ring
      _ = f w := by rw [quadraticChar_sq_one c.ne_zero, one_mul]
  have hζadd (j : ZMod n) :
      (qZeta F ξ : E) ^ (j + d).val = (qZeta F ξ : E) ^ j.val * (qZeta F ξ : E) ^ d.val :=
    zeta_pow_add_val_E hdim hq hξ j d
  have htr0 : Algebra.trace F E (qU F ξ : E) = 0 := by
    have hneg := trace_u_zeta_neg hdim hq hξ 0
    simp only [neg_zero, _root_.ZMod.val_zero, pow_zero, mul_one] at hneg
    exact (mul_eq_zero.mp (show (2 : F) * Algebra.trace F E (qU F ξ : E) = 0 by
      linear_combination hneg)).resolve_left (two_ne_zero_of_mod_eight hq)
  have hv0 (j : ZMod n) : signedIndicatorVec (xxswBlock0 F E ξ) j =
      quadraticChar F (Algebra.trace F E ((qU F ξ : E) * (qZeta F ξ : E) ^ j.val)) +
        if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst hj
      rw [signedIndicatorVec_apply, ite_eq_right_iff.mpr (by simp [mem_xxswBlock0_iff]),
        _root_.ZMod.val_zero, pow_zero, mul_one, htr0, quadraticChar_zero,
        ite_eq_left_iff.mpr (by simp)]; norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), add_zero]
      exact signedIndicatorVec_eq_char_at (trace_u_zeta_ne_zero hdim hq hξ j hj)
        (by simp [mem_xxswBlock0_iff, hj])
  have hP3 : ∑ j : ZMod n, f ((qZeta F ξ : E) ^ j.val) = ∑ j : ZMod n,
      signedIndicatorVec (xxswBlock3 F E ξ) j * signedIndicatorVec (xxswBlock3 F E ξ) (j + d) :=
    sum_congr rfl fun j _ ↦ by
      have hv3 (t : ZMod n) := signedIndicatorVec_eq_char_at
        (trace_zeta_ne_zero hdim hq hξ t) (mem_xxswBlock3_iff F E ξ t)
      simp only [f, hv3, ← hζadd]
  have hP1 : ∑ j : ZMod n, f ((ξ : E) * (qZeta F ξ : E) ^ j.val) = ∑ j : ZMod n,
      signedIndicatorVec (xxswBlock1 F E ξ) j * signedIndicatorVec (xxswBlock1 F E ξ) (j + d) :=
    sum_congr rfl fun j _ ↦ by
      have hv1 (t : ZMod n) := signedIndicatorVec_eq_char_at
        (trace_xi_zeta_ne_zero hdim hq hξ t) (mem_xxswBlock1_iff F E ξ t)
      simp only [f, hv1, mul_assoc, ← hζadd]
  have hP0 : ∑ j : ZMod n, f ((qU F ξ : E) * (qZeta F ξ : E) ^ j.val) = ∑ j : ZMod n,
      signedIndicatorVec (xxswBlock0 F E ξ) j * signedIndicatorVec (xxswBlock0 F E ξ) (j + d) := by
    let g : ZMod n → ℤ := fun t ↦
      quadraticChar F (Algebra.trace F E ((qU F ξ : E) * (qZeta F ξ : E) ^ t.val))
    have hdiff (j : ZMod n) :
        signedIndicatorVec (xxswBlock0 F E ξ) j * signedIndicatorVec (xxswBlock0 F E ξ) (j + d) -
          f ((qU F ξ : E) * (qZeta F ξ : E) ^ j.val) =
        (if j = -d then g (-d) else 0) + (if j = 0 then g d else 0) := by
      simp only [f, hv0, g, mul_assoc, ← hζadd]
      by_cases hj0 : j = 0 <;> by_cases hjd : j = -d
      · subst hj0; exact absurd (neg_eq_zero.mp hjd.symm) hd
      · subst hj0; simp only [_root_.ZMod.val_zero, pow_zero, mul_one, zero_add, htr0,
          quadraticChar_zero, ↓reduceIte, hjd, zero_mul, sub_zero, hd]; ring
      · subst hjd; simp only [neg_add_cancel, _root_.ZMod.val_zero, pow_zero, mul_one, htr0,
          quadraticChar_zero, ↓reduceIte, hj0, zero_add, add_zero, mul_zero, sub_zero]
      · have hjd0 : j + d ≠ 0 := fun h ↦ hjd (eq_neg_of_add_eq_zero_left h)
        simp only [hj0, hjd, hjd0, ↓reduceIte, add_zero, sub_self]
    have hsum := sum_congr (rfl : (univ : Finset (ZMod n)) = univ) fun j _ ↦ hdiff j
    simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_eq_left] at hsum
    have hp := quadraticChar_neg_trace_u_zeta hdim hq hξ d
    change g (-d) = -g d at hp; linarith
  obtain ⟨r₀, m, hzeq, hr₀⟩ := z_eq_u_pow_mul_zeta_pow hdim hq hξ
  have hP1_u : ∑ j : ZMod n, f ((ξ : E) * (qU F ξ : E) * (qZeta F ξ : E) ^ j.val) =
      ∑ j : ZMod n, signedIndicatorVec (xxswBlock1 F E ξ) j *
        signedIndicatorVec (xxswBlock1 F E ξ) (j + d) := by
    rw [← hP1]; refine Fintype.sum_equiv (Equiv.subLeft (m - d)) _ _ fun j ↦ ?_
    have hzk (t : ZMod n) : ((ξ : E) * (qZeta F ξ : E) ^ t.val) ^ Fintype.card F =
        (ξ : E) * (qU F ξ : E) ^ r₀.val * (qZeta F ξ : E) ^ (m - t).val := by
      have hξq : (ξ : E) ^ Fintype.card F = (ξ : E) * (qZ F ξ : E) := by
        have h1 := pow_add (ξ : E) 1 (Fintype.card F - 1)
        rwa [show 1 + (Fintype.card F - 1) = Fintype.card F by omega, pow_one] at h1
      have hzeqE : (qZ F ξ : E) = (qU F ξ : E) ^ r₀.val * (qZeta F ξ : E) ^ m.val := by
        exact_mod_cast congrArg Units.val hzeq
      rw [mul_pow, hξq, zeta_pow_val_pow_card hdim hq hξ t, hzeqE, sub_eq_add_neg,
        zeta_pow_add_val_E hdim hq hξ m (-t)]; ring
    have htr_a : Algebra.trace F E ((ξ : E) * (qZeta F ξ : E) ^ (m - d - j).val) =
        Algebra.trace F E ((ξ : E) * (qU F ξ : E) ^ r₀.val * (qZeta F ξ : E) ^ (j + d).val) := by
      rw [← trace_frobenius hdim, hzk (m - d - j), show m - (m - d - j) = j + d by abel]
    have htr_b :
        Algebra.trace F E ((ξ : E) * (qZeta F ξ : E) ^ (m - d - j).val * (qZeta F ξ : E) ^ d.val) =
        Algebra.trace F E ((ξ : E) * (qU F ξ : E) ^ r₀.val * (qZeta F ξ : E) ^ j.val) := by
      rw [mul_assoc, ← hζadd, ← trace_frobenius hdim, hzk (m - d - j + d),
        show m - (m - d - j + d) = j by abel]
    rw [Equiv.subLeft_apply]; dsimp only [f]
    rw [mul_assoc ((ξ : E) * (qU F ξ : E)), ← hζadd j, htr_a, htr_b]
    rcases hr₀ with h1 | h3
    · rw [h1, pow_one, mul_comm]
    · have hur : (qU F ξ : E) ^ r₀.val = -(qU F ξ : E) := by
        rw [h3, show (qU F ξ : E) ^ 3 = (qU F ξ : E) ^ 2 * (qU F ξ : E) by ring,
          u_sq_eq_neg_one hdim hq hξ, neg_one_mul]
      rw [hur]; simp only [mul_neg, neg_mul, map_neg, hqcneg, mul_comm]; ring
  have hbw := sum_zpowers_blocks_eq_zero hdim hq hξ f hf_unit (sum_f_units_eq_zero hdim hq hξ d hd)
  have hsum_w (a : Eˣ) : ∑ w : Subgroup.zpowers (qZ F ξ), f ((a : E) * (w.1 : E)) =
      ∑ r : Fin 4, ∑ j : ZMod n, f ((a : E) * (qU F ξ : E) ^ r.val * (qZeta F ξ : E) ^ j.val) := by
    rw [← Fintype.sum_bijective _ (zpowers_z_bijective hdim hq hξ) _
      (fun w ↦ f ((a : E) * (w.1 : E))) (fun _ ↦ rfl), Fintype.sum_prod_type]
    exact sum_congr rfl fun r _ ↦ sum_congr rfl fun j _ ↦ by
      simp [mul_assoc, Units.val_pow_eq_pow_val]
  have hu2 : (qU F ξ : E) ^ 2 = -1 := u_sq_eq_neg_one hdim hq hξ
  have hu3 : (qU F ξ : E) ^ 3 = -(qU F ξ : E) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hu2, neg_one_mul, pow_one]
  have hb0 : ∑ w : Subgroup.zpowers (qZ F ξ), f (w.1 : E) =
      2 * (∑ j : ZMod n, signedIndicatorVec (xxswBlock0 F E ξ) j *
          signedIndicatorVec (xxswBlock0 F E ξ) (j + d)) +
        2 * (∑ j : ZMod n, signedIndicatorVec (xxswBlock3 F E ξ) j *
          signedIndicatorVec (xxswBlock3 F E ξ) (j + d)) := by
    have h1 := hsum_w 1; simp only [Units.val_one, one_mul] at h1; rw [h1, _root_.Fin.sum_univ_four]
    simp only [_root_.Fin.val_zero, pow_zero, one_mul, _root_.Fin.val_one, pow_one,
      _root_.Fin.val_two, hu2, neg_one_mul, _root_.Fin.isValue,
      show (3 : Fin 4).val = 3 by rfl, hu3]
    simp_rw [neg_mul, hf_neg]; rw [hP3, hP0]; ring
  have hb1 : ∑ w : Subgroup.zpowers (qZ F ξ), f ((ξ : E) * (w.1 : E)) =
      4 * (∑ j : ZMod n, signedIndicatorVec (xxswBlock1 F E ξ) j *
        signedIndicatorVec (xxswBlock1 F E ξ) (j + d)) := by
    rw [hsum_w ξ, _root_.Fin.sum_univ_four]
    simp only [_root_.Fin.val_zero, pow_zero, mul_one, _root_.Fin.val_one, pow_one,
      _root_.Fin.val_two, hu2, mul_neg_one, _root_.Fin.isValue,
      show (3 : Fin 4).val = 3 by rfl, hu3]
    simp_rw [mul_neg, neg_mul, hf_neg]; rw [hP1, hP1_u]; ring
  rw [hb0, hb1] at hbw; dsimp only [n] at hbw; linarith

end

private lemma sum_sq_signedIndicatorVec_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) :
    ((Fintype.card G : ℤ) - 2 * (#X : ℤ)) ^ 2 =
      ∑ d : G, ∑ j : G, signedIndicatorVec X j * signedIndicatorVec X (j + d) := by
  rw [← sum_signedIndicatorVec X, pow_two, sum_mul]
  calc ∑ j : G, signedIndicatorVec X j * ∑ k : G, signedIndicatorVec X k
      = ∑ j : G, ∑ k : G, signedIndicatorVec X j * signedIndicatorVec X k :=
        sum_congr rfl fun j _ ↦ mul_sum _ _ _
    _ = ∑ j : G, ∑ d : G, signedIndicatorVec X j * signedIndicatorVec X (j + d) :=
        sum_congr rfl fun j _ ↦ (Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ ↦ rfl).symm
    _ = ∑ d : G, ∑ j : G, signedIndicatorVec X j * signedIndicatorVec X (j + d) := sum_comm

private lemma signedIndicatorVec_autocorr_eq_gram {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) (d : G) :
    ∑ j : G, signedIndicatorVec X j * signedIndicatorVec X (j + d) =
      (Fintype.card G : ℤ) - 4 * (#X : ℤ) + 4 * (addDiffCount X X d : ℤ) := by
  have hgram := signedIncMatrix_mul_transpose_apply X 0 d
  rw [sub_zero] at hgram; rw [← hgram, _root_.Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun j ↦ ?_
  simp [_root_.Matrix.transpose_apply, signedIncMatrix_apply, mul_comm]

end

section

/-- Complete finite-field structure theorem for the Xia–Xia–Seberry–Wu four-block family:
for a quadratic extension `E / F` with `|F| ≡ 3 [MOD 8]` and cyclic generator `ξ : Eˣ`,
proves all order and Frobenius relations, trace nonvanishing, skewness and size `(n - 1) / 2`
of block `0`, negation closure of block `3`, `X 1 = X 2`, `n ≤ ∑ i, #(X i)`, the
difference-family property in `ZMod n`, and the sum-of-squares identity. -/
theorem xxswFamily_properties {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 2)
    (hq : Fintype.card F % 8 = 3) (ξ : Eˣ) (hξ : ∀ x : Eˣ, x ∈ Subgroup.zpowers ξ) :
    let q := Fintype.card F; let n := (q + 1) / 4; let z := ξ ^ (q - 1)
    let ζ := z ^ 4; let u := z ^ n; let _ : NeZero n := ⟨by omega⟩
    Odd n ∧ orderOf z = 4 * n ∧ orderOf ζ = n ∧ orderOf u = 4 ∧
      (u : E) ^ 2 = -1 ∧ (u : E) ^ q = -(u : E) ∧ (z : E) ^ q = (z⁻¹ : E) ∧
      (ζ : E) ^ q = (ζ⁻¹ : E) ∧
      (∀ j : ZMod n, j ≠ 0 → Algebra.trace F E ((u : E) * (ζ : E) ^ j.val) ≠ 0) ∧
      (∀ j : ZMod n, Algebra.trace F E ((ζ : E) ^ j.val) ≠ 0) ∧
      (∀ j : ZMod n, Algebra.trace F E ((ξ : E) * (ζ : E) ^ j.val) ≠ 0) ∧
      IsSkewDiffSubset (xxswBlock0 F E ξ) ∧ #(xxswBlock0 F E ξ) = (n - 1) / 2 ∧
      (xxswBlock3 F E ξ).IsNegClosed ∧ xxswFamily F E ξ 1 = xxswFamily F E ξ 2 ∧
      n ≤ ∑ i : Fin 4, #(xxswFamily F E ξ i) ∧
      IsAddDifferenceFamily n (fun i ↦ #(xxswFamily F E ξ i))
        (∑ i : Fin 4, #(xxswFamily F E ξ i) - n) (xxswFamily F E ξ) ∧
      ((n : ℤ) - 2 * (#(xxswBlock0 F E ξ) : ℤ)) ^ 2 +
          2 * ((n : ℤ) - 2 * (#(xxswBlock1 F E ξ) : ℤ)) ^ 2 +
          ((n : ℤ) - 2 * (#(xxswBlock3 F E ξ) : ℤ)) ^ 2 = 4 * (n : ℤ) := by
  intro q n z ζ u _
  have := finite_of_finrank_two hdim
  classical
  let _ := Fintype.ofFinite E
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hcard0 : #(xxswBlock0 F E ξ) = (n - 1) / 2 := card_xxswBlock0 hdim hq hξ
  have hskew0 : IsSkewDiffSubset (xxswBlock0 F E ξ) := isSkewDiffSubset_xxswBlock0 hdim hq hξ
  have hneg3 : (xxswBlock3 F E ξ).IsNegClosed := by
    rw [isNegClosed_iff]; intro j hj; rw [mem_xxswBlock3_iff] at hj ⊢
    rwa [trace_zeta_neg hdim hq hξ j]
  have hpos3 : 1 ≤ #(xxswBlock3 F E ξ) := card_pos.mpr ⟨0, by
    rw [mem_xxswBlock3_iff, _root_.ZMod.val_zero, pow_zero,
      show Algebra.trace F E (1 : E) = (2 : F) by
        simpa [map_one, hdim, nsmul_eq_mul] using
          Algebra.trace_algebraMap (R := F) (S := E) (1 : F)]
    exact quadraticChar_two_eq_neg_one hdim hq hξ⟩
  have hauto := autocorr_sum_eq_zero hdim hq hξ
  have hssq : ((n : ℤ) - 2 * (#(xxswBlock0 F E ξ) : ℤ)) ^ 2 +
      2 * ((n : ℤ) - 2 * (#(xxswBlock1 F E ξ) : ℤ)) ^ 2 +
      ((n : ℤ) - 2 * (#(xxswBlock3 F E ξ) : ℤ)) ^ 2 = 4 * (n : ℤ) := by
    let P : Finset (ZMod n) → ZMod n → ℤ := fun A d ↦
      ∑ j : ZMod n, signedIndicatorVec A j * signedIndicatorVec A (j + d)
    have hsplit (A : Finset (ZMod n)) : ((n : ℤ) - 2 * (#A : ℤ)) ^ 2 =
        (n : ℤ) + ∑ d ∈ (univ : Finset (ZMod n)).erase 0, P A d := by
      have h0 : P A 0 = (n : ℤ) := by
        have h1 (j : ZMod n) : signedIndicatorVec A j * signedIndicatorVec A (j + 0) = 1 := by
          rw [add_zero]; rcases signedIndicatorVec_mem_pm_one A j with h | h <;> rw [h] <;> ring
        simp only [P, sum_congr rfl fun j _ ↦ h1 j, sum_const, card_univ, _root_.ZMod.card,
          nsmul_eq_mul, mul_one]
      have h1 := sum_sq_signedIndicatorVec_eq A; rw [_root_.ZMod.card] at h1
      dsimp only [P] at h0 ⊢; rw [h1, ← add_sum_erase univ _ (mem_univ (0 : ZMod n)), h0]
    calc ((n : ℤ) - 2 * (#(xxswBlock0 F E ξ) : ℤ)) ^ 2 +
          2 * ((n : ℤ) - 2 * (#(xxswBlock1 F E ξ) : ℤ)) ^ 2 +
          ((n : ℤ) - 2 * (#(xxswBlock3 F E ξ) : ℤ)) ^ 2
        = 4 * (n : ℤ) + ∑ d ∈ (univ : Finset (ZMod n)).erase 0,
            (P (xxswBlock0 F E ξ) d + 2 * P (xxswBlock1 F E ξ) d + P (xxswBlock3 F E ξ) d) := by
          rw [hsplit (xxswBlock0 F E ξ), hsplit (xxswBlock1 F E ξ), hsplit (xxswBlock3 F E ξ)]
          simp only [sum_add_distrib, mul_add, mul_sum]; ring
      _ = 4 * (n : ℤ) := by rw [sum_eq_zero fun d hd ↦ hauto d (mem_erase.mp hd).1, add_zero]
  have hsum_ge : n ≤ ∑ i : Fin 4, #(xxswFamily F E ξ i) := by
    rw [_root_.Fin.sum_univ_four]
    simp only [xxswFamily_zero, xxswFamily_one, xxswFamily_two, xxswFamily_three]
    set a₀ : ℤ := (n : ℤ) - 2 * (#(xxswBlock0 F E ξ) : ℤ)
    set a₁ : ℤ := (n : ℤ) - 2 * (#(xxswBlock1 F E ξ) : ℤ)
    set a₃ : ℤ := (n : ℤ) - 2 * (#(xxswBlock3 F E ξ) : ℤ)
    have ha0 : a₀ = 1 := by dsimp [a₀]; rw [hcard0]; omega
    have hbound : a₀ + 2 * a₁ + a₃ ≤ 2 * (n : ℤ) := by
      rcases eq_or_ne n 1 with hn1 | hn1
      · have : a₁ ≤ 1 := by dsimp [a₁]; omega
        have : a₃ ≤ -1 := by dsimp [a₃]; omega
        omega
      · rcases eq_or_ne n 3 with hn3 | hn3
        · have : a₃ ≤ 1 := by dsimp [a₃]; omega
          have : a₁ ≤ 2 := by by_contra hlt; push Not at hlt; nlinarith
          omega
        · have hn5 : (5 : ℤ) ≤ n := by rcases hodd with ⟨m, hm⟩; omega
          have hcs : (2 * a₁ + a₃) ^ 2 ≤ 3 * (2 * a₁ ^ 2 + a₃ ^ 2) := by
            nlinarith [sq_nonneg (a₁ - a₃)]
          have : 2 * a₁ + a₃ ≤ 2 * (n : ℤ) - 1 := by by_contra hlt; push Not at hlt; nlinarith
          linarith
    dsimp [a₀, a₁, a₃] at hbound; omega
  have hDF : IsAddDifferenceFamily n (fun i ↦ #(xxswFamily F E ξ i))
      (∑ i : Fin 4, #(xxswFamily F E ξ i) - n) (xxswFamily F E ξ) := by
    rw [isAddDifferenceFamily_iff]; refine ⟨_root_.ZMod.card n, fun _ ↦ rfl, fun d hd ↦ ?_⟩
    have h4eq : 4 * (n : ℤ) - 4 * ∑ i : Fin 4, (#(xxswFamily F E ξ i) : ℤ) +
        4 * ∑ i : Fin 4, (addDiffCount (xxswFamily F E ξ i) (xxswFamily F E ξ i) d : ℤ) = 0 := by
      have h0 := hauto d hd
      rw [signedIndicatorVec_autocorr_eq_gram, signedIndicatorVec_autocorr_eq_gram,
        signedIndicatorVec_autocorr_eq_gram, _root_.ZMod.card] at h0
      rw [_root_.Fin.sum_univ_four, _root_.Fin.sum_univ_four]
      simp only [xxswFamily_zero, xxswFamily_one, xxswFamily_two, xxswFamily_three]; linarith
    zify [hsum_ge]; linarith
  exact ⟨hodd, orderOf_z_eq hdim hq hξ, orderOf_zeta_eq hdim hq hξ, orderOf_u_eq hdim hq hξ,
    u_sq_eq_neg_one hdim hq hξ, u_pow_card_eq_neg hdim hq hξ, z_pow_card_eq_inv hdim hq hξ,
    zeta_pow_card_eq_inv hdim hq hξ, trace_u_zeta_ne_zero hdim hq hξ,
    trace_zeta_ne_zero hdim hq hξ, trace_xi_zeta_ne_zero hdim hq hξ,
    hskew0, hcard0, hneg3, rfl, hsum_ge, hDF, hssq⟩

private lemma xxsw_transfer {m n k₁ k₃ lam : ℕ} (h : m = n) [NeZero m] [NeZero n]
    (X : Fin 4 → Finset (ZMod m)) (hDF : IsAddDifferenceFamily m ![(m - 1) / 2, k₁, k₁, k₃] lam X)
    (hsum : (m - 1) / 2 + k₁ + k₁ + k₃ = m + lam) (h12 : X 1 = X 2)
    (hskew : IsSkewDiffSubset (X 0)) (hneg : (X 3).IsNegClosed) :
    ∃ Y : Fin 4 → Finset (ZMod n), IsAddDifferenceFamily n ![(n - 1) / 2, k₁, k₁, k₃] lam Y ∧
      (n - 1) / 2 + k₁ + k₁ + k₃ = n + lam ∧ Y 1 = Y 2 ∧
      IsSkewDiffSubset (Y 0) ∧ (Y 3).IsNegClosed := by
  subst h; exact ⟨X, by convert hDF, hsum, h12, by convert hskew, by convert hneg⟩

/-- Pure prime-power existence theorem for Xia–Xia–Seberry–Wu difference families:
for every prime power `q` with `q % 8 = 3`, setting `n := (q + 1) / 4`, there exist
`k₁ k₃ lam : ℕ` and a four-block family `X : Fin 4 → Finset (ZMod n)` satisfying
`IsAddDifferenceFamily n ![(n - 1) / 2, k₁, k₁, k₃] lam X`, `(n - 1) / 2 + k₁ + k₁ + k₃ = n + lam`,
`X 1 = X 2`, `IsSkewDiffSubset (X 0)`, and `(X 3).IsNegClosed`. -/
theorem exists_xxswDifferenceFamily {q : ℕ} (hq_pp : IsPrimePow q) (hq : q % 8 = 3) :
    let n := (q + 1) / 4; let _ : NeZero n := ⟨by omega⟩
    ∃ (k₁ k₃ lam : ℕ) (X : Fin 4 → Finset (ZMod n)),
      IsAddDifferenceFamily n ![(n - 1) / 2, k₁, k₁, k₃] lam X ∧
      (n - 1) / 2 + k₁ + k₁ + k₃ = n + lam ∧
      X 1 = X 2 ∧ IsSkewDiffSubset (X 0) ∧ (X 3).IsNegClosed := by
  intro n _
  obtain ⟨p, k, hp, hkpos, hpq⟩ := (isPrimePow_nat_iff q).mp hq_pp
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ := Fintype.ofFinite F
  let E := FiniteField.Extension F p 2
  have hcardF : Fintype.card F = q := by
    rw [← hpq, ← Nat.card_eq_fintype_card]; exact GaloisField.card p k hkpos.ne'
  have hdim : Module.finrank F E = 2 := FiniteField.finrank_extension F p 2
  have hqF : Fintype.card F % 8 = 3 := by rw [hcardF]; exact hq
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Eˣ)
  classical
  rcases xxswFamily_properties hdim hqF ξ hξ with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hskew0, hcard0, hneg3, h12, hsumge, hDF, _⟩
  let m := (Fintype.card F + 1) / 4; have _ : NeZero m := ⟨by omega⟩
  have hDF' : IsAddDifferenceFamily m
      ![(m - 1) / 2, #(xxswBlock1 F E ξ), #(xxswBlock1 F E ξ), #(xxswBlock3 F E ξ)]
      (∑ i : Fin 4, #(xxswFamily F E ξ i) - m) (xxswFamily F E ξ) := by
    refine ⟨hDF.card_group, fun i ↦ ?_, fun d hd ↦ hDF.sum_addDiffCount_eq hd⟩
    fin_cases i <;> dsimp [m] <;> simp [hcard0]
  have hsum : (m - 1) / 2 + #(xxswBlock1 F E ξ) + #(xxswBlock1 F E ξ) + #(xxswBlock3 F E ξ) =
      m + (∑ i : Fin 4, #(xxswFamily F E ξ i) - m) := by
    rw [← show ∑ i : Fin 4, #(xxswFamily F E ξ i) =
      (m - 1) / 2 + #(xxswBlock1 F E ξ) + #(xxswBlock1 F E ξ) + #(xxswBlock3 F E ξ) by
      rw [_root_.Fin.sum_univ_four]; simp [hcard0, m]]
    exact (Nat.add_sub_of_le hsumge).symm
  obtain ⟨Y, hY⟩ := xxsw_transfer (show m = n by dsimp [m, n]; rw [hcardF]) (xxswFamily F E ξ)
    hDF' hsum h12 (by rw [xxswFamily_zero]; exact hskew0) (by rw [xxswFamily_three]; exact hneg3)
  exact ⟨#(xxswBlock1 F E ξ), #(xxswBlock3 F E ξ), ∑ i : Fin 4, #(xxswFamily F E ξ i) - m, Y, hY⟩

end

section

/-- Base-case witness at `q = 3` (`n = 1`): produces a four-block Xia–Xia–Seberry–Wu difference
family in `ZMod 1`. -/
theorem exists_xxswDifferenceFamily_three :
    ∃ (k₁ k₃ lam : ℕ) (X : Fin 4 → Finset (ZMod 1)),
      IsAddDifferenceFamily 1 ![0, k₁, k₁, k₃] lam X ∧
      k₁ + k₁ + k₃ = 1 + lam ∧ X 1 = X 2 ∧ IsSkewDiffSubset (X 0) ∧ (X 3).IsNegClosed := by
  simpa using exists_xxswDifferenceFamily Nat.prime_three.isPrimePow (by decide : 3 % 8 = 3)

/-- Non-trivial prime-power witness at `q = 27 = 3 ^ 3` (`n = 7`): produces a four-block
Xia–Xia–Seberry–Wu difference family in `ZMod 7` with skew block size `3`. -/
theorem exists_xxswDifferenceFamily_twentySeven :
    ∃ (k₁ k₃ lam : ℕ) (X : Fin 4 → Finset (ZMod 7)),
      IsAddDifferenceFamily 7 ![3, k₁, k₁, k₃] lam X ∧
      3 + k₁ + k₁ + k₃ = 7 + lam ∧ X 1 = X 2 ∧ IsSkewDiffSubset (X 0) ∧ (X 3).IsNegClosed := by
  have hpp : IsPrimePow 27 := by
    rw [isPrimePow_nat_iff]; exact ⟨3, 3, Nat.prime_three, by norm_num, by norm_num⟩
  simpa using exists_xxswDifferenceFamily hpp (by decide : 27 % 8 = 3)

end

end Finset

end PaperLib
