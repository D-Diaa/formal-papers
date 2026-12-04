module

public import PaperLib.FieldTheory.FunctionField.GarciaStichtenoth.SplittingPlaces
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

import TauCeti.FieldTheory.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Genus
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Ramification Structure and Genus Bound of the Second Garcia–Stichtenoth Tower

This module classifies all places and ramification indices of the second recursive tower of
Garcia and Stichtenoth (1996) over a finite field `E` of cardinality `Q ^ 2` (`1 < Q`), proving
the explicit genus upper bound `genus E K < Q ^ (m + 1)`.

For a level-`m` tower `IsGSTower E Q m x`, every place `P` of `K / E` falls into one of four
mutually exclusive types determined by the orders of `x_0` and `s_i := x_i ^ (Q - 1) + 1`:
1. the unique infinite place `P_∞` (`ord(x_0) < 0`);
2. unramified regular places (`ord(x_0) = 0`, `ord(s_0) = 0`), where `ord(x_i) = ord(s_i) = 0` for
   all `i`;
3. the unique degree-`1` zero-tower place `Z_m` (`ord(x_i) > 0` for all `i`);
4. type-`r` places (`0 ≤ r ≤ m`), where `ord(x_i) > 0` for `i < r`, `ord(s_r) > 0`, and
   `ord(x_j) < 0` for `j > r`.

Using the exact algebraic cancellation identities for `w = -x_r ^ 2 / x_{2 r - 1 - m}`, every
type-`r` place stays unramified through level `2 r`, where it attains `ord(x_{2 r}) = -1` and then
ramifies totally with `m_P = 1` at every subsequent step. Applying the Hurwitz genus formula for
elementary abelian Artin–Schreier extensions gives the Garcia–Stichtenoth genus bound
`genus E K ≤ (Q ^ (k + 1) - 1) * (Q ^ k - 1)` for `m = 2 k` and `genus E K ≤ (Q ^ (k + 1) - 1) ^ 2`
for `m = 2 k + 1`, hence `genus E K < Q ^ (m + 1)` for all `m`.

## Main results

* `PaperLib.FieldTheory.IsGSTower.genus_le`: the Garcia–Stichtenoth genus upper bound at level `m`.
* `PaperLib.FieldTheory.IsGSTower.genus_lt`: the strict genus bound
  `TauCeti.genus E K < Q ^ (m + 1)`.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 7.4, Theorem 7.4.10.
-/

public section

open Polynomial TauCeti
open scoped IntermediateField BigOperators

namespace PaperLib.FieldTheory

section GenusProof

/-! ### 1. Exact Algebraic Cancellation Identities -/

private lemma neg_pow_Q_eq {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (z : K) :
    (-z) ^ Q = -(z ^ Q) := by
  have h1 : (-1 : E) ^ Q = -1 := by
    simpa [one_pow] using neg_pow_of_card_eq_sq hQ hcard (1 : E)
  have hK : (-1 : K) ^ Q = -1 := by
    have := congrArg (algebraMap E K) h1
    simpa using this
  rw [neg_eq_neg_one_mul, mul_pow, hK, neg_one_mul]

private lemma gs_u_sub_x_eq {K : Type*} [Field K] {Q : ℕ} (hQ : 1 < Q) {a : K}
    (hs : a ^ (Q - 1) + 1 ≠ 0) :
    a ^ Q / (a ^ (Q - 1) + 1) - a = -(a / (a ^ (Q - 1) + 1)) := by
  have hQ1 : Q = (Q - 1) + 1 := by omega
  have haQ : a ^ Q = a ^ (Q - 1) * a := by rw [← pow_succ, ← hQ1]
  field_simp [hs]
  linear_combination haQ

private lemma gs_cancel_first {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hsa : a ^ (Q - 1) + 1 ≠ 0) (hsb : b ^ (Q - 1) + 1 ≠ 0)
    (heq : b ^ Q + b = a ^ Q / (a ^ (Q - 1) + 1)) :
    b ^ Q / (b ^ (Q - 1) + 1) - ((-b ^ 2 / a) ^ Q + (-b ^ 2 / a)) =
      (b * a ^ (Q - 1) + b ^ Q) / (a ^ (Q - 1) + 1) := by
  have hQ1 : Q = (Q - 1) + 1 := by omega
  have haQ : a ^ Q = a ^ (Q - 1) * a := by rw [← pow_succ, ← hQ1]
  have hbQ : b ^ Q = b ^ (Q - 1) * b := by rw [← pow_succ, ← hQ1]
  have hneg : (-b ^ 2 / a) ^ Q = -(b ^ (2 * Q) / a ^ Q) := by
    rw [neg_div, neg_pow_Q_eq hQ hcard, div_pow, ← pow_mul]
  have haQ0 : a ^ Q ≠ 0 := pow_ne_zero Q ha
  have hmul : (b ^ Q + b) * (a ^ (Q - 1) + 1) = a ^ Q := by
    rw [heq, div_mul_cancel₀ _ hsa]
  have hsb_mul : b * (b ^ (Q - 1) + 1) = b ^ Q + b := by rw [mul_add, mul_one, mul_comm b, ← hbQ]
  have h1 : b ^ Q / (b ^ (Q - 1) + 1) = b ^ Q * b * (a ^ (Q - 1) + 1) / a ^ Q := by
    rw [div_eq_div_iff hsb haQ0]
    calc b ^ Q * a ^ Q = b ^ Q * ((b ^ Q + b) * (a ^ (Q - 1) + 1)) := by rw [hmul]
      _ = b ^ Q * (b * (b ^ (Q - 1) + 1) * (a ^ (Q - 1) + 1)) := by rw [hsb_mul]
      _ = b ^ Q * b * (a ^ (Q - 1) + 1) * (b ^ (Q - 1) + 1) := by ring
  rw [h1, hneg, show b ^ (2 * Q) = (b ^ Q) ^ 2 by rw [mul_comm, pow_mul]]
  rw [show -b ^ 2 / a = -(b ^ 2 * a ^ (Q - 1) / a ^ Q) by
    rw [haQ]; field_simp [ha]]
  field_simp [haQ0, hsa]
  linear_combination (b * a ^ (Q - 1) + b ^ Q) * hmul

private lemma gs_cancel_step {K : Type*} [Field K] {Q : ℕ} (hQ : 1 < Q) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hsa : a ^ (Q - 1) + 1 ≠ 0)
    (heq : b ^ Q + b = a ^ Q / (a ^ (Q - 1) + 1)) :
    1 / a ^ Q + 1 / a - 1 / b = -(b ^ (Q - 1) * (a ^ (Q - 1) + 1) / a ^ Q) := by
  have hQ1 : Q = (Q - 1) + 1 := by omega
  have haQ : a ^ Q = a ^ (Q - 1) * a := by rw [← pow_succ, ← hQ1]
  have hbQ : b ^ Q = b ^ (Q - 1) * b := by rw [← pow_succ, ← hQ1]
  have haQ0 : a ^ Q ≠ 0 := pow_ne_zero Q ha
  have hmul : (b ^ Q + b) * (a ^ (Q - 1) + 1) = a ^ Q := by
    rw [heq, div_mul_cancel₀ _ hsa]
  rw [show (1 : K) / a = a ^ (Q - 1) / a ^ Q by rw [haQ]; field_simp [ha]]
  field_simp [hb, haQ0]
  linear_combination -(a ^ (Q - 1) + 1) * hbQ + hmul

/-! ### 2. Elementary Coordinate Order Classification at Any Place -/

private lemma ord_s_of_ord_neg {E K : Type*} [Field E] [Field K] [Algebra E K] {Q : ℕ}
    (hQ : 1 < Q) (P : Place E K) {a : K} (ha : P.ord a < 0) :
    P.ord (a ^ (Q - 1) + 1) = ((Q - 1 : ℕ) : ℤ) * P.ord a := by
  have ha0 : a ≠ 0 := fun h => by subst h; simp at ha
  have h1 : P.ord (a ^ (Q - 1)) = ((Q - 1 : ℕ) : ℤ) * P.ord a := P.ord_pow a (Q - 1)
  have hlt : P.ord (a ^ (Q - 1)) < P.ord (1 : K) := by
    rw [h1, P.ord_one]
    have : (0 : ℤ) < ((Q - 1 : ℕ) : ℤ) := by omega
    nlinarith
  rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero _ ha0) one_ne_zero hlt.ne, min_eq_left hlt.le, h1]

private lemma ord_s_of_ord_pos {E K : Type*} [Field E] [Field K] [Algebra E K] {Q : ℕ}
    (hQ : 1 < Q) (P : Place E K) {a : K} (ha : 0 < P.ord a) :
    P.ord (a ^ (Q - 1) + 1) = 0 := by
  have ha0 : a ≠ 0 := fun h => by subst h; simp at ha
  have h1 : P.ord (a ^ (Q - 1)) = ((Q - 1 : ℕ) : ℤ) * P.ord a := P.ord_pow a (Q - 1)
  have hgt : P.ord (1 : K) < P.ord (a ^ (Q - 1)) := by
    rw [h1, P.ord_one]
    have : (0 : ℤ) < ((Q - 1 : ℕ) : ℤ) := by omega
    nlinarith
  rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero _ ha0) one_ne_zero hgt.ne',
    min_eq_right hgt.le, P.ord_one]

private lemma ord_u_of_ord_neg {E K : Type*} [Field E] [Field K] [Algebra E K] {Q : ℕ}
    (hQ : 1 < Q) (P : Place E K) {a : K} (ha : P.ord a < 0) (hs : a ^ (Q - 1) + 1 ≠ 0) :
    P.ord (a ^ Q / (a ^ (Q - 1) + 1)) = P.ord a := by
  have ha0 : a ≠ 0 := fun h => by subst h; simp at ha
  rw [P.ord_div (pow_ne_zero Q ha0) hs, P.ord_pow, ord_s_of_ord_neg hQ P ha]
  have : 1 ≤ Q := by omega
  zify [this]
  ring

private lemma ord_u_of_ord_pos {E K : Type*} [Field E] [Field K] [Algebra E K] {Q : ℕ}
    (hQ : 1 < Q) (P : Place E K) {a : K} (ha : 0 < P.ord a) (hs : a ^ (Q - 1) + 1 ≠ 0) :
    P.ord (a ^ Q / (a ^ (Q - 1) + 1)) = (Q : ℤ) * P.ord a := by
  have ha0 : a ≠ 0 := fun h => by subst h; simp at ha
  rw [P.ord_div (pow_ne_zero Q ha0) hs, P.ord_pow, ord_s_of_ord_pos hQ P ha, sub_zero]

private lemma ord_pow_add_self_of_ord_neg {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q : ℕ} (hQ : 1 < Q) (P : Place E K) {b : K} (hb : P.ord b < 0) :
    P.ord (b ^ Q + b) = (Q : ℤ) * P.ord b := by
  have hb0 : b ≠ 0 := fun h => by subst h; simp at hb
  have h1 : P.ord (b ^ Q) = (Q : ℤ) * P.ord b := P.ord_pow b Q
  have hlt : P.ord (b ^ Q) < P.ord b := by rw [h1]; nlinarith
  rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero Q hb0) hb0 hlt.ne, min_eq_left hlt.le, h1]

private lemma ord_pow_add_self_of_ord_pos {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q : ℕ} (hQ : 1 < Q) (P : Place E K) {b : K} (hb : 0 < P.ord b) :
    P.ord (b ^ Q + b) = P.ord b := by
  have hb0 : b ≠ 0 := fun h => by subst h; simp at hb
  have h1 : P.ord (b ^ Q) = (Q : ℤ) * P.ord b := P.ord_pow b Q
  have hgt : P.ord b < P.ord (b ^ Q) := by rw [h1]; nlinarith
  rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero Q hb0) hb0 hgt.ne', min_eq_right hgt.le]

private lemma ord_pow_add_self_of_ord_zero {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q : ℕ} (hQ : 1 < Q) (P : Place E K) {b : K} (hb0 : b ≠ 0) (hb : P.ord b = 0)
    (hs : b ^ (Q - 1) + 1 ≠ 0) :
    P.ord (b ^ Q + b) = P.ord (b ^ (Q - 1) + 1) := by
  have hQ1 : Q = (Q - 1) + 1 := by omega
  have hbQ : b ^ Q = b ^ (Q - 1) * b := by rw [← pow_succ, ← hQ1]
  have hfac : b ^ Q + b = b * (b ^ (Q - 1) + 1) := by rw [hbQ]; ring
  rw [hfac, P.ord_mul hb0 hs, hb, zero_add]

private lemma ord_s_nonneg_of_ord_zero {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q : ℕ} (P : Place E K) {a : K} (ha : P.ord a = 0) :
    0 ≤ P.ord (a ^ (Q - 1) + 1) := by
  rw [← P.mem_integers_iff_ord_nonneg]
  exact add_mem (pow_mem (P.mem_integers_iff_ord_nonneg.mpr ha.ge) _) (one_mem _)

/-- Step transition of orders across `b ^ Q + b = a ^ Q / (a ^ (Q - 1) + 1)`. -/
private lemma gs_ord_step_of_zero_zero {E K : Type*} [Field E] [Field K] [Algebra E K] {Q : ℕ}
    (hQ : 1 < Q) (P : Place E K) {a b : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hsa : a ^ (Q - 1) + 1 ≠ 0) (hsb : b ^ (Q - 1) + 1 ≠ 0)
    (heq : b ^ Q + b = a ^ Q / (a ^ (Q - 1) + 1))
    (ha : P.ord a = 0) (hs : P.ord (a ^ (Q - 1) + 1) = 0) :
    P.ord b = 0 ∧ P.ord (b ^ (Q - 1) + 1) = 0 := by
  have hu : P.ord (b ^ Q + b) = 0 := by
    rw [heq, P.ord_div (pow_ne_zero Q ha0) hsa, P.ord_pow, ha, hs]; ring
  have hb_eq : P.ord b = 0 := by
    rcases lt_trichotomy (P.ord b) 0 with hlt | heq0 | hgt
    · have := ord_pow_add_self_of_ord_neg hQ P hlt; nlinarith
    · exact heq0
    · have := ord_pow_add_self_of_ord_pos hQ P hgt; omega
  exact ⟨hb_eq, by rw [← ord_pow_add_self_of_ord_zero hQ P hb0 hb_eq hsb, hu]⟩

private lemma gs_ord_step_of_neg {E K : Type*} [Field E] [Field K] [Algebra E K] {Q : ℕ}
    (hQ : 1 < Q) (P : Place E K) {a b : K} (hsa : a ^ (Q - 1) + 1 ≠ 0)
    (hb0 : b ≠ 0) (hsb : b ^ (Q - 1) + 1 ≠ 0)
    (heq : b ^ Q + b = a ^ Q / (a ^ (Q - 1) + 1)) (ha : P.ord a < 0) :
    P.ord b < 0 ∧ (Q : ℤ) * P.ord b = P.ord a := by
  have hu : P.ord (b ^ Q + b) = P.ord a := by
    rw [heq, ord_u_of_ord_neg hQ P ha hsa]
  have hb_neg : P.ord b < 0 := by
    rcases lt_trichotomy (P.ord b) 0 with hlt | heq0 | hgt
    · exact hlt
    · have h1 := ord_pow_add_self_of_ord_zero hQ P hb0 heq0 hsb
      have h2 := ord_s_nonneg_of_ord_zero (Q := Q) P heq0
      omega
    · have := ord_pow_add_self_of_ord_pos hQ P hgt; omega
  exact ⟨hb_neg, by rw [← ord_pow_add_self_of_ord_neg hQ P hb_neg, hu]⟩

private lemma gs_ord_step_of_s_pos {E K : Type*} [Field E] [Field K] [Algebra E K] {Q : ℕ}
    (hQ : 1 < Q) (P : Place E K) {a b : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hsa : a ^ (Q - 1) + 1 ≠ 0) (hsb : b ^ (Q - 1) + 1 ≠ 0)
    (heq : b ^ Q + b = a ^ Q / (a ^ (Q - 1) + 1))
    (ha : P.ord a = 0) (hs : 0 < P.ord (a ^ (Q - 1) + 1)) :
    P.ord b < 0 ∧ (Q : ℤ) * P.ord b = -P.ord (a ^ (Q - 1) + 1) := by
  have hu : P.ord (b ^ Q + b) = -P.ord (a ^ (Q - 1) + 1) := by
    rw [heq, P.ord_div (pow_ne_zero Q ha0) hsa, P.ord_pow, ha]; ring
  have hb_neg : P.ord b < 0 := by
    rcases lt_trichotomy (P.ord b) 0 with hlt | heq0 | hgt
    · exact hlt
    · have h1 := ord_pow_add_self_of_ord_zero hQ P hb0 heq0 hsb
      have h2 := ord_s_nonneg_of_ord_zero (Q := Q) P heq0
      omega
    · have := ord_pow_add_self_of_ord_pos hQ P hgt; omega
  exact ⟨hb_neg, by rw [← ord_pow_add_self_of_ord_neg hQ P hb_neg, hu]⟩

private lemma gs_ord_step_of_pos {E K : Type*} [Field E] [Field K] [Algebra E K] {Q : ℕ}
    (hQ : 1 < Q) (P : Place E K) {a b : K} (hb0 : b ≠ 0)
    (hsa : a ^ (Q - 1) + 1 ≠ 0) (hsb : b ^ (Q - 1) + 1 ≠ 0)
    (heq : b ^ Q + b = a ^ Q / (a ^ (Q - 1) + 1)) (ha : 0 < P.ord a) :
    (0 < P.ord b ∧ P.ord b = (Q : ℤ) * P.ord a) ∨
    (P.ord b = 0 ∧ P.ord (b ^ (Q - 1) + 1) = (Q : ℤ) * P.ord a) := by
  have hu : P.ord (b ^ Q + b) = (Q : ℤ) * P.ord a := by
    rw [heq, ord_u_of_ord_pos hQ P ha hsa]
  rcases lt_trichotomy (P.ord b) 0 with hlt | heq0 | hgt
  · have := ord_pow_add_self_of_ord_neg hQ P hlt; nlinarith
  · right
    exact ⟨heq0, by rw [← ord_pow_add_self_of_ord_zero hQ P hb0 heq0 hsb, hu]⟩
  · left
    exact ⟨hgt, by rw [← ord_pow_add_self_of_ord_pos hQ P hgt, hu]⟩

/-- Place type classification predicate for a tower `x : Fin (m + 1) → K`:
`IsTypeR Q m x P r` means `P` first leaves the zero locus at index `r` (so `ord(x_i) > 0` for
`i < r`, `ord(x_r) = 0`, and `ord(x_r ^ (Q - 1) + 1) > 0`). -/
private def IsTypeR {E K : Type*} [Field E] [Field K] [Algebra E K] (Q m : ℕ)
    (x : Fin (m + 1) → K) (P : Place E K) (r : Fin (m + 1)) : Prop :=
  (∀ i : Fin (m + 1), i < r → 0 < P.ord (x i)) ∧
    P.ord (x r) = 0 ∧ 0 < P.ord (x r ^ (Q - 1) + 1)

private lemma isTypeR_ord_profile {E K : Type*} [Field E] [Field K] [Algebra E K] {Q m : ℕ}
    (hQ : 1 < Q) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) {P : Place E K}
    {r : Fin (m + 1)} (hP : IsTypeR Q m x P r) :
    (∀ i : Fin (m + 1), i < r → P.ord (x i) = (Q : ℤ) ^ i.val * P.ord (x 0)) ∧
    (0 < r.val → P.ord (x r ^ (Q - 1) + 1) = (Q : ℤ) ^ r.val * P.ord (x 0)) ∧
    (∀ j : Fin (m + 1), r < j → P.ord (x j) < 0 ∧
      (Q : ℤ) ^ (j.val - r.val) * P.ord (x j) = -P.ord (x r ^ (Q - 1) + 1)) := by
  have hpre : ∀ (k : ℕ) (hk : k < r.val),
      P.ord (x ⟨k, by omega⟩) = (Q : ℤ) ^ k * P.ord (x 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < r.val := by omega
      have hpos_k : 0 < P.ord (x ⟨k, by omega⟩) := hP.1 ⟨k, by omega⟩ hk'
      have hpos_s : 0 < P.ord (x ⟨k + 1, by omega⟩) := hP.1 ⟨k + 1, by omega⟩ hk
      rcases gs_ord_step_of_pos hQ P (h.coord_ne_zero hQ ⟨k + 1, by omega⟩)
          (h.s_ne_zero hQ ⟨k, by omega⟩) (h.s_ne_zero hQ ⟨k + 1, by omega⟩)
          (h.equation ⟨k, by omega⟩) hpos_k with ⟨_, heq⟩ | ⟨h0, _⟩
      · rw [heq, ih hk', pow_succ']; ring
      · omega
  have hs_eq : 0 < r.val → P.ord (x r ^ (Q - 1) + 1) = (Q : ℤ) ^ r.val * P.ord (x 0) := by
    intro hr0
    have hprev_lt : (⟨r.val - 1, by omega⟩ : Fin (m + 1)) < r := Fin.mk_lt_mk.mpr (by omega)
    have hpos_prev : 0 < P.ord (x ⟨r.val - 1, by omega⟩) := hP.1 _ hprev_lt
    have heq_step : x r ^ Q + x r =
        x ⟨r.val - 1, by omega⟩ ^ Q / (x ⟨r.val - 1, by omega⟩ ^ (Q - 1) + 1) := by
      have h1 := h.equation ⟨r.val - 1, by omega⟩
      have hidx : (⟨r.val - 1, by omega⟩ : Fin m).succ = r := by ext; simp; omega
      simpa [hidx] using h1
    rcases gs_ord_step_of_pos hQ P (h.coord_ne_zero hQ r)
        (h.s_ne_zero hQ ⟨r.val - 1, by omega⟩) (h.s_ne_zero hQ r) heq_step hpos_prev with
      ⟨hpos_r, _⟩ | ⟨_, hs_r⟩
    · linarith [hP.2.1]
    · rw [hs_r, hpre (r.val - 1) (by omega), ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel hr0]
  have hpost : ∀ (d : ℕ) (hd : r.val + d + 1 ≤ m),
      P.ord (x ⟨r.val + d + 1, by omega⟩) < 0 ∧
      (Q : ℤ) ^ (d + 1) * P.ord (x ⟨r.val + d + 1, by omega⟩) = -P.ord (x r ^ (Q - 1) + 1) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have heq_step : x ⟨r.val + 1, by omega⟩ ^ Q + x ⟨r.val + 1, by omega⟩ =
          x r ^ Q / (x r ^ (Q - 1) + 1) := by
        have h1 := h.equation ⟨r.val, by omega⟩
        have hcast : (⟨r.val, by omega⟩ : Fin m).castSucc = r := Fin.ext rfl
        have hsucc : (⟨r.val, by omega⟩ : Fin m).succ = ⟨r.val + 1, by omega⟩ := Fin.ext rfl
        simpa [hcast, hsucc] using h1
      simpa using gs_ord_step_of_s_pos hQ P (h.coord_ne_zero hQ r)
        (h.coord_ne_zero hQ ⟨r.val + 1, by omega⟩) (h.s_ne_zero hQ r)
        (h.s_ne_zero hQ ⟨r.val + 1, by omega⟩) heq_step hP.2.1 hP.2.2
    | succ d ih =>
      intro hd
      obtain ⟨hneg_d, hmul_d⟩ := ih (by omega)
      have heq_step : x ⟨r.val + d + 2, by omega⟩ ^ Q + x ⟨r.val + d + 2, by omega⟩ =
          x ⟨r.val + d + 1, by omega⟩ ^ Q / (x ⟨r.val + d + 1, by omega⟩ ^ (Q - 1) + 1) := by
        have h1 := h.equation ⟨r.val + d + 1, by omega⟩
        have hcast : (⟨r.val + d + 1, by omega⟩ : Fin m).castSucc = ⟨r.val + d + 1, by omega⟩ :=
          Fin.ext rfl
        have hsucc : (⟨r.val + d + 1, by omega⟩ : Fin m).succ = ⟨r.val + d + 2, by omega⟩ :=
          Fin.ext (by simp [Nat.add_assoc])
        simpa [hcast, hsucc] using h1
      obtain ⟨hneg_s, hmul_s⟩ := gs_ord_step_of_neg hQ P
        (h.s_ne_zero hQ ⟨r.val + d + 1, by omega⟩)
        (h.coord_ne_zero hQ ⟨r.val + d + 2, by omega⟩)
        (h.s_ne_zero hQ ⟨r.val + d + 2, by omega⟩) heq_step hneg_d
      refine ⟨hneg_s, ?_⟩
      calc (Q : ℤ) ^ (d + 2) * P.ord (x ⟨r.val + d + 2, by omega⟩)
          = (Q : ℤ) ^ (d + 1) * ((Q : ℤ) * P.ord (x ⟨r.val + d + 2, by omega⟩)) := by
            rw [pow_succ]; ring
        _ = (Q : ℤ) ^ (d + 1) * P.ord (x ⟨r.val + d + 1, by omega⟩) := by rw [hmul_s]
        _ = -P.ord (x r ^ (Q - 1) + 1) := hmul_d
  refine ⟨fun i hi => hpre i.val hi, hs_eq, fun j hj => ?_⟩
  have h1 := hpost (j.val - r.val - 1) (by omega)
  have hidx : (⟨r.val + (j.val - r.val - 1) + 1, by omega⟩ : Fin (m + 1)) = j := by
    ext; dsimp; omega
  have hexp : j.val - r.val - 1 + 1 = j.val - r.val := by omega
  simpa [hidx, hexp] using h1

private lemma isTypeR_unique {E K : Type*} [Field E] [Field K] [Algebra E K] {Q m : ℕ}
    {x : Fin (m + 1) → K} {P : Place E K} {r₁ r₂ : Fin (m + 1)}
    (h₁ : IsTypeR Q m x P r₁) (h₂ : IsTypeR Q m x P r₂) : r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [h₂.1 r₁ hlt, h₁.2.1]
  · linarith [h₁.1 r₂ hgt, h₂.2.1]

/-- Four-way dichotomy for any place `P` of a Garcia–Stichtenoth tower `IsGSTower E Q m x`. -/
private lemma place_dichotomy {E K : Type*} [Field E] [Field K] [Algebra E K] {Q m : ℕ}
    (hQ : 1 < Q) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (P : Place E K) :
    P.ord (x 0) < 0 ∨
    (∀ i : Fin (m + 1), P.ord (x i) = 0 ∧ P.ord (x i ^ (Q - 1) + 1) = 0) ∨
    (∀ i : Fin (m + 1), 0 < P.ord (x i)) ∨
    (∃ r : Fin (m + 1), IsTypeR Q m x P r) := by
  rcases lt_trichotomy (P.ord (x 0)) 0 with hneg | hzero | hpos
  · exact Or.inl hneg
  · have hs0 : 0 ≤ P.ord (x 0 ^ (Q - 1) + 1) := ord_s_nonneg_of_ord_zero P hzero
    rcases eq_or_lt_of_le hs0 with hs0_eq | hs0_pos
    · right; left
      have hind : ∀ (k : ℕ) (hk : k ≤ m),
          P.ord (x ⟨k, by omega⟩) = 0 ∧ P.ord (x ⟨k, by omega⟩ ^ (Q - 1) + 1) = 0 := by
        intro k
        induction k with
        | zero => intro _; exact ⟨hzero, hs0_eq.symm⟩
        | succ k ih =>
          intro hk
          obtain ⟨h1, h2⟩ := ih (by omega)
          exact gs_ord_step_of_zero_zero hQ P (h.coord_ne_zero hQ ⟨k, by omega⟩)
            (h.coord_ne_zero hQ ⟨k + 1, by omega⟩) (h.s_ne_zero hQ ⟨k, by omega⟩)
            (h.s_ne_zero hQ ⟨k + 1, by omega⟩) (h.equation ⟨k, by omega⟩) h1 h2
      intro i
      exact hind i.val (by omega)
    · right; right; right
      exact ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i), hzero, hs0_pos⟩
  · by_cases hall : ∀ i : Fin (m + 1), 0 < P.ord (x i)
    · exact Or.inr (Or.inr (Or.inl hall))
    · push Not at hall
      let bad : Finset (Fin (m + 1)) := Finset.univ.filter fun i => P.ord (x i) ≤ 0
      have hbad_ne : bad.Nonempty := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let r := bad.min' hbad_ne
      have hr_mem : r ∈ bad := Finset.min'_mem bad hbad_ne
      have hr_le : P.ord (x r) ≤ 0 := (Finset.mem_filter.mp hr_mem).2
      have hr_prev : ∀ i : Fin (m + 1), i < r → 0 < P.ord (x i) := by
        intro i hi
        by_contra hle
        push Not at hle
        have himem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        exact not_le_of_gt hi (Finset.min'_le bad i himem)
      have hr0 : 0 < r.val := by
        by_contra h0
        have hr_eq : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [hr_eq] at hr_le
        omega
      have hpos_prev : 0 < P.ord (x ⟨r.val - 1, by omega⟩) :=
        hr_prev ⟨r.val - 1, by omega⟩ (show r.val - 1 < r.val by omega)
      have heq_step : x r ^ Q + x r =
          x ⟨r.val - 1, by omega⟩ ^ Q / (x ⟨r.val - 1, by omega⟩ ^ (Q - 1) + 1) := by
        have h1 := h.equation ⟨r.val - 1, by omega⟩
        have hidx : (⟨r.val - 1, by omega⟩ : Fin m).succ = r := by ext; simp; omega
        simpa [hidx] using h1
      rcases gs_ord_step_of_pos hQ P (h.coord_ne_zero hQ r)
          (h.s_ne_zero hQ ⟨r.val - 1, by omega⟩) (h.s_ne_zero hQ r) heq_step hpos_prev with
        ⟨hpos_r, _⟩ | ⟨hr_eq0, hs_eq⟩
      · omega
      · right; right; right
        exact ⟨r, hr_prev, hr_eq0, by rw [hs_eq]; nlinarith⟩

/-! ### 3. Opaque-Base One-Step Extension Helpers -/

/-- Unramified degree sum bound: above any finite set `S` of places of `F₀`, the places of `K`
restricting into `S` have degree sum at most `[K : F₀] * ∑ P ∈ S, P.degree`. -/
private lemma sum_degree_over_le {E F₀ K : Type*} [Field E] [Field F₀] [Field K]
    [Algebra E F₀] [Algebra E K] [Algebra F₀ K] [IsScalarTower E F₀ K]
    [FiniteDimensional F₀ K] (S : Finset (Place E F₀)) (S' : Finset (Place E K))
    (hmap : ∀ P' ∈ S', P'.restrict E F₀ ∈ S) :
    ∑ P' ∈ S', P'.degree ≤ Module.finrank F₀ K * ∑ P ∈ S, P.degree := by
  classical
  have hfib : ∀ P ∈ S,
      ∑ P' ∈ S'.filter (fun P' => P'.restrict E F₀ = P), P'.degree ≤
        Module.finrank F₀ K * P.degree := by
    intro P _
    let fib := S'.filter fun P' => P'.restrict E F₀ = P
    have hsum_rel : ∑ P' ∈ fib, Place.relativeDegree E F₀ P' ≤ Module.finrank F₀ K := by
      calc ∑ P' ∈ fib, Place.relativeDegree E F₀ P'
          ≤ ∑ P' ∈ fib, Place.ramificationIdx F₀ P' * Place.relativeDegree E F₀ P' :=
            Finset.sum_le_sum fun P' _ =>
              Nat.le_mul_of_pos_left _ (Place.ramificationIdx_pos F₀ P')
        _ ≤ Module.finrank F₀ K :=
            Place.sum_ramificationIdx_mul_relativeDegree_le_finrank E F₀ P fib
              fun P' hP' => (Finset.mem_filter.mp hP').2
    calc ∑ P' ∈ fib, P'.degree
        = ∑ P' ∈ fib, P.degree * Place.relativeDegree E F₀ P' := by
          refine Finset.sum_congr rfl fun P' hP' => ?_
          rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := E) (F := F₀),
            (Finset.mem_filter.mp hP').2]
      _ = P.degree * ∑ P' ∈ fib, Place.relativeDegree E F₀ P' := by rw [← Finset.mul_sum]
      _ ≤ P.degree * Module.finrank F₀ K := Nat.mul_le_mul_left _ hsum_rel
      _ = Module.finrank F₀ K * P.degree := mul_comm _ _
  calc ∑ P' ∈ S', P'.degree
      = ∑ P ∈ S, ∑ P' ∈ S'.filter (fun P' => P'.restrict E F₀ = P), P'.degree := by
        rw [Finset.sum_fiberwise_of_maps_to hmap]
    _ ≤ ∑ P ∈ S, Module.finrank F₀ K * P.degree := Finset.sum_le_sum hfib
    _ = Module.finrank F₀ K * ∑ P ∈ S, P.degree := by rw [← Finset.mul_sum]

/-- At a place `P` of `F₀` with a simple pole `P.ord u = -1` of an elementary abelian Artin–Schreier
step `y ^ Q + y = u`, there is at most one place `P'` above `P`, and any such `P'` satisfies
`P'.ord y = -1`, `e(P' | P) = Q`, and `P'.degree = P.degree`. -/
private lemma gsStep_totallyRamified_of_ord_neg_one {E F₀ K : Type*} [Field E] [Fintype E]
    [Field F₀] [Field K] [Algebra E F₀] [Algebra E K] [Algebra F₀ K] [IsScalarTower E F₀ K]
    [FiniteDimensional F₀ K] {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {y : K} {u : F₀} (hgen : F₀⟮y⟯ = ⊤) (hy : y ^ Q + y = algebraMap F₀ K u)
    {P : Place E F₀} (hu : P.ord u = -1) :
    (∀ P' : Place E K, P'.restrict E F₀ = P →
      P'.ord y = -1 ∧ Place.ramificationIdx F₀ P' = Q ∧ P'.degree = P.degree) ∧
    (∀ P₁ P₂ : Place E K, P₁.restrict E F₀ = P → P₂.restrict E F₀ = P → P₁ = P₂) := by
  obtain ⟨V_fintype, hV_card, hV_alg, hV_poly⟩ := map_gsSubgroup_props (F := F₀) hQ hcard
  let V : AddSubgroup F₀ := (gsSubgroup E Q hQ hcard).map (algebraMap E F₀).toAddMonoidHom
  let _ : Fintype V := V_fintype
  have hyV : aeval y V.additivePolynomial = algebraMap F₀ K u := by
    rw [hV_poly, map_add, map_pow, aeval_X]; exact hy
  have hprop : ∀ P' : Place E K, P'.restrict E F₀ = P →
      P'.ord y = -1 ∧ Place.ramificationIdx F₀ P' = Q ∧ P'.degree = P.degree ∧
      Module.finrank F₀ K = Q := by
    intro P' hP'
    have hu' : (P'.restrict E F₀).ord u < 0 := by rw [hP', hu]; omega
    have hcop : Int.gcd (Fintype.card V) ((P'.restrict E F₀).ord u) = 1 := by
      rw [hP', hu]; simp
    have hord := Place.ord_eq_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
      E F₀ V hV_alg hgen hyV hu' hcop
    have hram := Place.ramificationIdx_eq_card_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
      E F₀ V hV_alg hgen hyV hu' hcop
    have hfin := Place.finrank_eq_card_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
      E F₀ V hV_alg hgen hyV hu' hcop
    have hrel_le := Place.ramificationIdx_mul_relativeDegree_le_finrank E F₀ P'
    have hrel_pos := Place.one_le_relativeDegree E F₀ P'
    rw [hram, hfin, hV_card] at hrel_le
    have hrel : Place.relativeDegree E F₀ P' = 1 := by nlinarith
    have hdeg : P'.degree = P.degree := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := E) (F := F₀), hP', hrel,
        mul_one]
    exact ⟨by rwa [hP', hu] at hord, hram.trans hV_card, hdeg, hfin.trans hV_card⟩
  refine ⟨fun P' hP' => let ⟨a, b, c, _⟩ := hprop P' hP'; ⟨a, b, c⟩, fun P₁ P₂ h₁ h₂ => ?_⟩
  by_contra hne
  classical
  have h1 := hprop P₁ h₁
  have h2 := hprop P₂ h₂
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank E F₀ P {P₁, P₂}
    (by intro Q' hQ'; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ'
        rcases hQ' with rfl | rfl <;> assumption)
  rw [Finset.sum_pair hne, h1.2.1, h2.2.1, h1.2.2.2] at hsum
  have hpos1 := Place.one_le_relativeDegree E F₀ P₁
  have hpos2 := Place.one_le_relativeDegree E F₀ P₂
  nlinarith

private lemma sum_degree_over_totallyRamified_le {E F₀ K : Type*} [Field E] [Fintype E]
    [Field F₀] [Field K] [Algebra E F₀] [Algebra E K] [Algebra F₀ K] [IsScalarTower E F₀ K]
    [FiniteDimensional F₀ K] {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {y : K} {u : F₀} (hgen : F₀⟮y⟯ = ⊤) (hy : y ^ Q + y = algebraMap F₀ K u)
    (S : Finset (Place E F₀)) (hS : ∀ P ∈ S, P.ord u = -1)
    (S' : Finset (Place E K)) (hmap : ∀ P' ∈ S', P'.restrict E F₀ ∈ S) :
    ∑ P' ∈ S', P'.degree ≤ ∑ P ∈ S, P.degree := by
  classical
  have hfib : ∀ P ∈ S,
      ∑ P' ∈ S'.filter (fun P' => P'.restrict E F₀ = P), P'.degree ≤ P.degree := by
    intro P hP
    set fib := S'.filter fun P' => P'.restrict E F₀ = P
    obtain ⟨hprop, huniq⟩ := gsStep_totallyRamified_of_ord_neg_one hQ hcard hgen hy (hS P hP)
    by_cases hne : fib.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hne
      have hfib_eq : fib = {P₀} := by
        ext P'
        simp only [Finset.mem_singleton]
        refine ⟨fun hP' => huniq P' P₀ (Finset.mem_filter.mp hP').2 (Finset.mem_filter.mp hP₀).2,
          fun heq => heq ▸ hP₀⟩
      rw [hfib_eq, Finset.sum_singleton]
      exact (hprop P₀ (Finset.mem_filter.mp hP₀).2).2.2.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Nat.zero_le _
  calc ∑ P' ∈ S', P'.degree
      = ∑ P ∈ S, ∑ P' ∈ S'.filter (fun P' => P'.restrict E F₀ = P), P'.degree := by
        rw [Finset.sum_fiberwise_of_maps_to hmap]
    _ ≤ ∑ P ∈ S, P.degree := Finset.sum_le_sum hfib

/-- Unramifiedness and integrality of `y - w` at a place where `u - (w ^ Q + w) ∈ P.integers`. -/
private lemma gsStep_unramified_of_exists_reg {E F₀ K : Type*} [Field E] [Fintype E]
    [Field F₀] [Field K] [Algebra E F₀] [Algebra E K] [Algebra F₀ K] [IsScalarTower E F₀ K]
    [FiniteDimensional F₀ K] {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {y : K} {u : F₀} (hgen : F₀⟮y⟯ = ⊤) (hy : y ^ Q + y = algebraMap F₀ K u)
    (P' : Place E K) {w : F₀} (hreg : u - (w ^ Q + w) ∈ (P'.restrict E F₀).integers) :
    Place.ramificationIdx F₀ P' = 1 ∧ y - algebraMap F₀ K w ∈ P'.integers := by
  obtain ⟨V_fintype, _, hV_alg, hV_poly⟩ := map_gsSubgroup_props (F := F₀) hQ hcard
  let V : AddSubgroup F₀ := (gsSubgroup E Q hQ hcard).map (algebraMap E F₀).toAddMonoidHom
  let _ : Fintype V := V_fintype
  have hyV : aeval y V.additivePolynomial = algebraMap F₀ K u := by
    rw [hV_poly, map_add, map_pow, aeval_X]; exact hy
  let _ := V.isGalois_of_aeval_additivePolynomial_eq hyV hgen
  have hregV : u - aeval w V.additivePolynomial ∈ (P'.restrict E F₀).integers := by
    rw [hV_poly, map_add, map_pow, aeval_X]; exact hreg
  have hram : Place.ramificationIdx F₀ P' = 1 :=
    Place.ramificationIdx_eq_one_of_exists_sub_aeval_additivePolynomial_mem_integers
      E F₀ V hV_alg hgen hyV ⟨w, hregV⟩
  have hint : y - algebraMap F₀ K w ∈ P'.integers := by
    have haeval : aeval (y - algebraMap F₀ K w) V.additivePolynomial =
        algebraMap F₀ K (u - aeval w V.additivePolynomial) := by
      rw [AddSubgroup.aeval_additivePolynomial_sub, hyV, aeval_algebraMap_apply, map_sub]
    rw [P'.mem_integers_iff_ord_nonneg]
    by_contra hlt
    push Not at hlt
    have h1 := (Place.ord_aeval_additivePolynomial_neg_iff E F₀ V hV_alg (P' := P')
      (y - algebraMap F₀ K w)).mpr hlt
    rw [haeval, Place.ord_algebraMap_restrict E F₀ P'] at h1
    have h2 : 0 ≤ (P'.restrict E F₀).ord (u - aeval w V.additivePolynomial) :=
      (P'.restrict E F₀).mem_integers_iff_ord_nonneg.mp hregV
    have hpos : (0 : ℤ) < (Place.ramificationIdx F₀ P' : ℤ) :=
      Int.natCast_pos.mpr (Place.ramificationIdx_pos F₀ P')
    nlinarith
  exact ⟨hram, hint⟩

/-- Kummer splitting of the unique degree-`1` zero-tower place `Z₀` across one Artin–Schreier step:
`Z₀` splits into `1` degree-`1` zero place (`ord(y) > 0`) and `Q - 1` degree-`1` places with
`ord(y) = 0 ∧ ord(y ^ (Q - 1) + 1) > 0`, all unramified over `Z₀`. -/
private lemma gsStep_zero_kummer {E F₀ K : Type*} [Field E] [Fintype E]
    [Field F₀] [Field K] [Algebra E F₀] [Algebra E K] [Algebra F₀ K] [IsScalarTower E F₀ K]
    [FiniteDimensional F₀ K] {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (hFF₀ : IsFunctionField E F₀) (hfin_step : Module.finrank F₀ K = Q)
    {y : K} {u : F₀} (hgen : F₀⟮y⟯ = ⊤) (hy : y ^ Q + y = algebraMap F₀ K u)
    (Z₀ : Place E F₀) (hZ₀_deg : Z₀.degree = 1) (hu_pos : 0 < Z₀.ord u) :
    (∃! Z₁ : Place E K, Z₁.restrict E F₀ = Z₀ ∧ 0 < Z₁.ord y) ∧
    (∀ P' : Place E K, P'.restrict E F₀ = Z₀ →
      P'.degree = 1 ∧ Place.ramificationIdx F₀ P' = 1) ∧
    (∀ S' : Finset (Place E K),
      (∀ P' ∈ S', P'.restrict E F₀ = Z₀ ∧ P'.ord y = 0 ∧ 0 < P'.ord (y ^ (Q - 1) + 1)) →
      ∑ P' ∈ S', P'.degree ≤ Q - 1) := by
  classical
  have hu_int : u ∈ Z₀.integers := Z₀.mem_integers_iff_ord_nonneg.mpr hu_pos.le
  have hu_res : IsLocalRing.residue Z₀.integers ⟨u, hu_int⟩ = 0 := by
    rw [Z₀.residue_eq_zero_iff_valuation_lt_one, Z₀.valuation_lt_one_iff_ord_pos
      (fun h0 => by subst h0; simp at hu_pos)]
    exact hu_pos
  let φ : Z₀.integers[X] := X ^ Q + X - C ⟨u, hu_int⟩
  have hφ_mon : φ.Monic := by
    dsimp [φ]; rw [add_sub_assoc]
    exact monic_X_pow_add ((degree_X_sub_C_le _).trans_lt (by simpa [degree_X_pow] using hQ))
  have hφ_deg : φ.natDegree = Q := by
    dsimp [φ]
    rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt
      ((degree_X_sub_C_le _).trans_lt (by simpa [degree_X_pow] using hQ)), natDegree_X_pow]
  have hy_root : aeval y (φ.map (algebraMap Z₀.integers F₀)) = 0 := by
    have hφ_map : φ.map (algebraMap Z₀.integers F₀) = X ^ Q + X - C u := by
      simp only [φ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]; rfl
    rw [hφ_map, map_sub, map_add, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr hy
  have hmin : φ.map (algebraMap Z₀.integers F₀) = minpoly F₀ y := by
    have hdeg_min : (minpoly F₀ y).natDegree = Q := by
      rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F₀ y), hgen,
        IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hfin_step]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (IsIntegral.of_finite F₀ y)) (hφ_mon.map _) (minpoly.dvd F₀ y hy_root)
      (by rw [hφ_mon.natDegree_map, hφ_deg, hdeg_min])
  let V := gsSubgroup E Q hQ hcard
  let γ : V → Z₀.ResidueField[X] := fun c => X - C (algebraMap E Z₀.ResidueField c.1)
  have hγ_mon : ∀ c, (γ c).Monic := fun _ => monic_X_sub_C _
  have hγ_irr : ∀ c, Irreducible (γ c) := fun _ => irreducible_X_sub_C _
  have hγ_inj : Function.Injective γ := fun c₁ c₂ hEq => by
    have hC : C (algebraMap E Z₀.ResidueField c₁.1) = C (algebraMap E Z₀.ResidueField c₂.1) := by
      linear_combination -hEq
    exact Subtype.ext ((algebraMap E Z₀.ResidueField).injective (C_injective hC))
  have hγ_prod : ∏ c : V, γ c = φ.map (IsLocalRing.residue Z₀.integers) := by
    have h1 : φ.map (IsLocalRing.residue Z₀.integers) =
        (X ^ Q + X : E[X]).map (algebraMap E Z₀.ResidueField) := by
      simp [φ, hu_res]
    rw [h1, ← additivePolynomial_gsSubgroup hQ hcard, AddSubgroup.additivePolynomial_eq_prod,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun c _ => by simp [γ]
  obtain ⟨e_pl, he_pl⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := E)
    hFF₀ Z₀ hgen hmin hγ_mon hγ_irr hγ_inj hγ_prod
  have hdeg_all : ∀ P' : Place E K, P'.restrict E F₀ = Z₀ → P'.degree = 1 := by
    intro P' hP'
    have hrel : Place.relativeDegree E F₀ P' = 1 := by
      have := he_pl (e_pl.symm ⟨P', hP'⟩)
      simp only [Equiv.apply_symm_apply] at this
      simpa [γ] using this
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := E) (F := F₀), hP', hZ₀_deg,
      hrel, mul_one]
  have hram_all : ∀ P' : Place E K, P'.restrict E F₀ = Z₀ → Place.ramificationIdx F₀ P' = 1 := by
    intro P' hP'
    exact (gsStep_unramified_of_exists_reg hQ hcard hgen hy P' (w := 0) (by
      rw [hP', zero_pow (by omega : Q ≠ 0), add_zero, sub_zero]; exact hu_int)).1
  have hfor : ∀ c : V, ∃ Q' : {Q' : Place E K // Q'.restrict E F₀ = Z₀},
      Q'.1.valuation (y - algebraMap E K c.1) < 1 := by
    intro c
    have hgmap_c : (X - C (algebraMap E Z₀.integers c.1)).map
        (IsLocalRing.residue Z₀.integers) = γ c := by
      simp [γ, Place.algebraMap_residueField]
    have hdvd_c : γ c ∣ φ.map (IsLocalRing.residue Z₀.integers) := by
      rw [← hγ_prod]; exact Finset.dvd_prod_of_mem γ (Finset.mem_univ c)
    obtain ⟨Qc, hQc_res, hQc_val, -⟩ :=
      Place.exists_restrict_eq_of_irreducible_map_residue (k' := E) hFF₀ Z₀ y hmin
        (hgmap_c ▸ hγ_irr c) (hgmap_c ▸ hdvd_c)
    rw [map_sub, Place.integersEval_X, Place.integersEval_algebraMap] at hQc_val
    exact ⟨⟨Qc, hQc_res⟩, hQc_val⟩
  choose Q_of hQ_of using hfor
  have hQ_inj : Function.Injective Q_of := fun c₁ c₂ hEq => by
    have h1 := hQ_of c₁
    have h2 := hQ_of c₂
    rw [hEq] at h1
    exact Subtype.ext ((Q_of c₂).1.eq_of_valuation_sub_lt_one h1 h2)
  have hQ_surj : Function.Surjective Q_of :=
    (Finite.injective_iff_surjective_of_equiv e_pl).mp hQ_inj
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : Q ≠ 0), zero_add] at hy
    have hu0 : u = 0 := (algebraMap F₀ K).injective (by simpa using hy.symm)
    subst hu0; simp at hu_pos
  let c0 : V := 0
  have hZ1_pos : 0 < (Q_of c0).1.ord y := by
    have h1 := hQ_of c0
    simp only [c0, ZeroMemClass.coe_zero, map_zero, sub_zero] at h1
    exact ((Q_of c0).1.valuation_lt_one_iff_ord_pos hy0).mp h1
  refine ⟨⟨(Q_of c0).1, ⟨(Q_of c0).2, hZ1_pos⟩, ?_⟩,
    fun P' hP' => ⟨hdeg_all P' hP', hram_all P' hP'⟩, ?_⟩
  · intro P' ⟨hP'res, hP'pos⟩
    obtain ⟨c, hc⟩ := hQ_surj ⟨P', hP'res⟩
    have hval1 : P'.valuation (y - algebraMap E K c.1) < 1 := by
      have := hQ_of c; rwa [hc] at this
    have hval0 : P'.valuation (y - algebraMap E K (0 : E)) < 1 := by
      rw [map_zero, sub_zero, P'.valuation_lt_one_iff_ord_pos hy0]; exact hP'pos
    have hc0 : c = c0 := Subtype.ext (P'.eq_of_valuation_sub_lt_one hval1 hval0)
    rw [hc0] at hc
    exact congrArg Subtype.val hc.symm
  · intro S' hS'
    have hnot_in : (Q_of c0).1 ∉ S' := fun hmem => by
      have h0 := (hS' _ hmem).2.1; omega
    have hsum_deg : ∑ P' ∈ S', P'.degree = S'.card := by
      calc ∑ P' ∈ S', P'.degree = ∑ _P' ∈ S', 1 :=
            Finset.sum_congr rfl fun P' hP' => hdeg_all P' (hS' P' hP').1
        _ = S'.card := by simp
    rw [hsum_deg]
    let f_sub : {P' : Place E K // P' ∈ S'} → {Q' : Place E K // Q'.restrict E F₀ = Z₀} :=
      fun P' => ⟨P'.1, (hS' P'.1 P'.2).1⟩
    have hf_inj : Function.Injective f_sub := fun a b hab =>
      Subtype.ext (congrArg (Subtype.val : {Q' : Place E K // Q'.restrict E F₀ = Z₀} → Place E K)
        hab)
    let S_sub : Finset {Q' : Place E K // Q'.restrict E F₀ = Z₀} := S'.attach.image f_sub
    have hcard_eq : S_sub.card = S'.card := by
      dsimp only [S_sub]
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
    let _ : Fintype {Q' : Place E K // Q'.restrict E F₀ = Z₀} := Fintype.ofEquiv _ e_pl
    have htot : Fintype.card {Q' : Place E K // Q'.restrict E F₀ = Z₀} = Q :=
      (Fintype.card_congr e_pl).symm.trans (card_gsSubgroup hQ hcard)
    have hnot_sub : Q_of c0 ∉ S_sub := by
      intro hmem
      obtain ⟨P', _, hEq⟩ := Finset.mem_image.mp hmem
      exact hnot_in (congrArg Subtype.val hEq ▸ P'.2)
    have hle : S_sub.card + 1 ≤ Fintype.card {Q' : Place E K // Q'.restrict E F₀ = Z₀} := by
      have hsub : insert (Q_of c0) S_sub ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot_sub, Finset.card_univ] at this
      exact this
    omega

/-- Opaque-base wrapper for
`TauCeti.two_mul_genus_sub_two_eq_of_exists_reduced_additivePolynomial_poles` when every ramified
place in `S` has simple reduced pole (`m_P = 1`). -/
private lemma gsStep_hurwitz_simple_poles {E F₀ K : Type*} [Field E] [Fintype E]
    [Field F₀] [Field K] [Algebra E F₀] [Algebra E K] [Algebra F₀ K] [IsScalarTower E F₀ K]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (hFF₀ : IsFunctionField E F₀) (hex₀ : IsIntegrallyClosedIn E F₀)
    {y : K} {u : F₀} (hgen : F₀⟮y⟯ = ⊤) (hy : y ^ Q + y = algebraMap F₀ K u)
    (S : Finset (Place E F₀)) (hS : S.Nonempty)
    (hpole : ∀ P ∈ S, P.ord u = -1)
    (hreg : ∀ P ∉ S, ∃ w : F₀, u - (w ^ Q + w) ∈ P.integers) :
    2 * (TauCeti.genus E K : ℤ) - 2 =
      (Q : ℤ) * (2 * (TauCeti.genus E F₀ : ℤ) - 2) +
        2 * ((Q : ℤ) - 1) * ∑ P ∈ S, (P.degree : ℤ) := by
  obtain ⟨V_fintype, hV_card, hV_alg, hV_poly⟩ := map_gsSubgroup_props (F := F₀) hQ hcard
  let V : AddSubgroup F₀ := (gsSubgroup E Q hQ hcard).map (algebraMap E F₀).toAddMonoidHom
  let _ : Fintype V := V_fintype
  have hyV : aeval y V.additivePolynomial = algebraMap F₀ K u := by
    rw [hV_poly, map_add, map_pow, aeval_X]; exact hy
  have hformula := TauCeti.two_mul_genus_sub_two_eq_of_exists_reduced_additivePolynomial_poles
    V hFF₀ hex₀ hV_alg hgen hyV S (fun _ => 1) hS
    (fun P hP => ⟨0, by
      rw [hV_poly, map_add, map_pow, aeval_X, zero_pow (by omega : Q ≠ 0), add_zero, sub_zero,
        hpole P hP]; rfl, Nat.zero_lt_one, Nat.coprime_one_right _⟩)
    (fun P hP => by
      obtain ⟨w, hw⟩ := hreg P hP
      exact ⟨w, by rw [hV_poly, map_add, map_pow, aeval_X]; exact hw⟩)
  rw [hV_card] at hformula
  rw [hformula]
  have hsum : ∑ P ∈ S, ((1 : ℕ) + 1 : ℤ) * (P.degree : ℤ) = 2 * ∑ P ∈ S, (P.degree : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => by ring
  rw [hsum]
  ring

/-! ### 4. Inductive Ramification & Genus Bound Package -/

/-- The Garcia–Stichtenoth exact genus formula at level `m`:
`(Q ^ (k + 1) - 1) * (Q ^ k - 1)` for `m = 2 k`, and `(Q ^ (k + 1) - 1) ^ 2` for `m = 2 k + 1`. -/
private def gsGenusBound (Q m : ℕ) : ℕ :=
  if m % 2 = 0 then (Q ^ (m / 2 + 1) - 1) * (Q ^ (m / 2) - 1)
  else (Q ^ (m / 2 + 1) - 1) ^ 2

private lemma gsGenusBound_zero (Q : ℕ) : gsGenusBound Q 0 = 0 := by
  simp [gsGenusBound]

private lemma gsGenusBound_step (Q m : ℕ) (hQ : 1 < Q) :
    2 * (gsGenusBound Q (m + 1) : ℤ) - 2 =
      (Q : ℤ) * (2 * (gsGenusBound Q m : ℤ) - 2) +
        2 * ((Q : ℤ) - 1) * (Q : ℤ) ^ (m / 2 + 1) := by
  have h1 : ∀ k : ℕ, 1 ≤ Q ^ k := fun k => Nat.one_le_pow k Q (by omega)
  have hpos : ∀ k : ℕ, ((Q ^ k - 1 : ℕ) : ℤ) = (Q : ℤ) ^ k - 1 := fun k => by
    rw [Int.ofNat_sub (h1 k)]; push_cast; rfl
  by_cases he : m % 2 = 0
  · have hodd : (m + 1) % 2 ≠ 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 := by omega
    simp only [gsGenusBound, he, hodd, ↓reduceIte, hdiv]
    push_cast [hpos]
    ring
  · have hev : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
    simp only [gsGenusBound, he, hev, ↓reduceIte, hdiv]
    push_cast [hpos]
    rw [show m / 2 + 1 + 1 = (m / 2 + 1) + 1 from rfl, pow_succ]
    ring

private lemma gsGenusBound_lt (Q m : ℕ) (hQ : 1 < Q) : gsGenusBound Q m < Q ^ (m + 1) := by
  have h1 : ∀ k : ℕ, 1 ≤ Q ^ k := fun k => Nat.one_le_pow k Q (by omega)
  by_cases he : m % 2 = 0
  · simp only [gsGenusBound, he, ↓reduceIte]
    have hmul : (Q ^ (m / 2 + 1) - 1) * (Q ^ (m / 2) - 1) < Q ^ (m / 2 + 1) * Q ^ (m / 2) := by
      have ha : 1 ≤ Q ^ (m / 2 + 1) := h1 _
      have hb : 1 ≤ Q ^ (m / 2) := h1 _
      have hlt : Q ^ (m / 2 + 1) - 1 < Q ^ (m / 2 + 1) := by omega
      calc (Q ^ (m / 2 + 1) - 1) * (Q ^ (m / 2) - 1)
          ≤ (Q ^ (m / 2 + 1) - 1) * Q ^ (m / 2) := Nat.mul_le_mul_left _ (by omega)
        _ < Q ^ (m / 2 + 1) * Q ^ (m / 2) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    rw [← pow_add, show m / 2 + 1 + m / 2 = m + 1 by omega] at hmul
    exact hmul
  · simp only [gsGenusBound, he, ↓reduceIte]
    have hlt : Q ^ (m / 2 + 1) - 1 < Q ^ (m / 2 + 1) := by have := h1 (m / 2 + 1); omega
    have hsq : (Q ^ (m / 2 + 1) - 1) ^ 2 < (Q ^ (m / 2 + 1)) ^ 2 :=
      Nat.pow_lt_pow_left hlt (by norm_num)
    rw [← pow_mul, show (m / 2 + 1) * 2 = m + 1 by omega] at hsq
    exact hsq

/-- Inductive invariant package for all places and the genus of a level-`m` Garcia–Stichtenoth
tower `IsGSTower E Q m x`. -/
private structure GSTowerRamData {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) : Prop where
  /-- Unique degree-`1` zero-tower place with `ord(x_0) = 1` and `ord(x_i) > 0` for all `i`. -/
  zero_uniq : ∃! Z : Place E K, ∀ i : Fin (m + 1), 0 < Z.ord (x i)
  zero_props : ∀ Z : Place E K, (∀ i : Fin (m + 1), 0 < Z.ord (x i)) →
    Z.degree = 1 ∧ Z.ord (x 0) = 1
  /-- Type-`0` places have `ord(s_0) = 1` at `m = 0` and `ord(x_m) = -1` for `m ≥ 1`. -/
  type0_ord : ∀ P : Place E K, IsTypeR Q m x P 0 →
    (m = 0 → P.ord (x 0 ^ (Q - 1) + 1) = 1) ∧
    (0 < m → P.ord (x (Fin.last m)) = -1)
  /-- Type-`r` (`r ≥ 1`) places stay unramified (`ord(x_0) = 1`) and satisfy the cancellation
  integrality invariant up to `m < 2 r`, and have `ord(x_m) = -1` for `m ≥ 2 r`. -/
  typeR_inv : ∀ (P : Place E K) (r : Fin (m + 1)), 0 < r.val → IsTypeR Q m x P r →
    (m < 2 * r.val → P.ord (x 0) = 1 ∧
      (∀ hr : r.val < m,
        x (Fin.last m) + x r ^ 2 / x ⟨2 * r.val - m, by omega⟩ ∈ P.integers)) ∧
    (2 * r.val ≤ m → P.ord (x (Fin.last m)) = -1)
  /-- Degree sum bound for type-`r` places: `≤ (Q - 1) * Q ^ min(m - r, r)`. -/
  typeR_deg_sum : ∀ (r : Fin (m + 1)) (S : Finset (Place E K)),
    (∀ P ∈ S, IsTypeR Q m x P r) →
    ∑ P ∈ S, P.degree ≤ (Q - 1) * Q ^ min (m - r.val) r.val
  /-- Explicit Garcia–Stichtenoth genus upper bound at level `m`. -/
  genus_le : TauCeti.genus E K ≤ gsGenusBound Q m

/-- Base case `m = 0` of `GSTowerRamData`. -/
private theorem gsTowerRamData_zero {E K : Type*} [Field E] [Fintype E]
    [Field K] [Algebra E K] {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin 1 → K} (h : IsGSTower E Q 0 x) : GSTowerRamData h := by
  classical
  have htop : E⟮x 0⟯ = ⊤ := by
    have hrange : Set.range x = {x 0} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm, fun hy => ⟨0, hy.symm⟩⟩
    simpa [hrange] using h.adjoin_eq_top
  let eRat : RatFunc E ≃ₐ[E] K :=
    (RatFunc.algEquivOfTranscendental (x 0) h.transcendental_zero).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have heRat_X : eRat RatFunc.X = x 0 := by
    change ((RatFunc.algEquivOfTranscendental (x 0) h.transcendental_zero RatFunc.X :
      E⟮x 0⟯) : K) = x 0
    rw [RatFunc.algEquivOfTranscendental_X]
  have heRat_sub : ∀ c : E, eRat (RatFunc.X - RatFunc.C c) = x 0 - algebraMap E K c := fun c => by
    rw [map_sub, heRat_X, RatFunc.algebraMap_eq_C.symm, AlgEquiv.commutes]
  have hord_map : ∀ (P : Place E K) (z : RatFunc E),
      (P.map eRat.symm).ord z = P.ord (eRat z) := fun P z => by
    rw [Place.ord_map]; simp
  let Z0 : Place E K := (Place.adicOfIrreducible (irreducible_X (R := E))).map eRat
  have hZ0_iff : ∀ P : Place E K, (∀ i : Fin 1, 0 < P.ord (x i)) ↔ P = Z0 := by
    intro P
    constructor
    · intro hpos
      have h1 : 0 < (P.map eRat.symm).ord (RatFunc.X : RatFunc E) := by
        rw [hord_map, heRat_X]; exact hpos 0
      have h2 := Place.ord_X_pos_iff.mp h1
      rw [← Place.map_map_symm eRat P, h2]
    · rintro rfl i
      rw [Fin.eq_zero i, ← heRat_X, Place.ord_map_apply, Place.ord_adicOfIrreducible_X_self]
      omega
  -- Factorization `X ^ (Q - 1) + 1 = ∏_{c ∈ V \ {0}} (X - C c)` over `E[X]`.
  let Vset : Finset E := (gsSubgroup E Q hQ hcard : Set E).toFinset
  let V0 : Finset E := Vset.erase 0
  have hV0_card : V0.card = Q - 1 := by
    have h0mem : (0 : E) ∈ Vset := by
      simp [Vset]
    rw [Finset.card_erase_of_mem h0mem]
    have hcard_fin : Vset.card = Q := by
      rw [Set.toFinset_card]; exact card_gsSubgroup hQ hcard
    omega
  have hs0_prod : x 0 ^ (Q - 1) + 1 = ∏ c ∈ V0, (x 0 - algebraMap E K c) := by
    have hpoly : (X ^ Q + X : E[X]) = X * ∏ c ∈ V0, (X - C c) := by
      rw [← additivePolynomial_gsSubgroup hQ hcard, AddSubgroup.additivePolynomial_eq_prod]
      have h1 : ∏ c : gsSubgroup E Q hQ hcard, (X - C (c : E)) =
          ∏ c ∈ Vset, (X - C c) := by
        rw [← Finset.prod_coe_sort Vset]
        exact Fintype.prod_equiv
          { toFun := fun c => ⟨c.1, Set.mem_toFinset.mpr c.2⟩
            invFun := fun c => ⟨c.1, Set.mem_toFinset.mp c.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun _ => rfl
      rw [h1]
      have h0mem : (0 : E) ∈ Vset := by simp [Vset]
      rw [← Finset.mul_prod_erase _ _ h0mem, map_zero, sub_zero]
    have hQ1 : Q = (Q - 1) + 1 := by omega
    have hpoly_s : (X ^ (Q - 1) + 1 : E[X]) = ∏ c ∈ V0, (X - C c) := by
      have hXQ : (X : E[X]) ^ Q = X ^ (Q - 1) * X := by rw [← pow_succ, ← hQ1]
      have hfac : (X ^ Q + X : E[X]) = X * (X ^ (Q - 1) + 1) := by rw [hXQ]; ring
      rw [hfac] at hpoly
      exact mul_left_cancel₀ X_ne_zero hpoly
    have h2 := congrArg (aeval (x 0)) hpoly_s
    simpa [map_prod, map_add, map_pow, map_sub, aeval_X, aeval_C] using h2
  have htype0_char : ∀ P : Place E K, IsTypeR Q 0 x P 0 →
      ∃ c ∈ V0, P = (Place.adicOfIrreducible (irreducible_X_sub_C c)).map eRat := by
    intro P hP
    have hne : ∀ c ∈ V0, x 0 - algebraMap E K c ≠ 0 := fun c _ h0 => by
      have : x 0 = algebraMap E K c := sub_eq_zero.mp h0
      exact h.transcendental_zero (this ▸ isAlgebraic_algebraMap c)
    have hsum : P.ord (x 0 ^ (Q - 1) + 1) = ∑ c ∈ V0, P.ord (x 0 - algebraMap E K c) := by
      rw [hs0_prod, P.ord_prod _ hne]
    have hpos_sum : 0 < ∑ c ∈ V0, P.ord (x 0 - algebraMap E K c) := hsum ▸ hP.2.2
    have hex : ∃ c ∈ V0, 0 < P.ord (x 0 - algebraMap E K c) := by
      by_contra hall
      push Not at hall
      have hle : ∑ c ∈ V0, P.ord (x 0 - algebraMap E K c) ≤ 0 :=
        Finset.sum_nonpos fun c hc => hall c hc
      omega
    obtain ⟨c, hcV, hcpos⟩ := hex
    have h1 : 0 < (P.map eRat.symm).ord (RatFunc.X - RatFunc.C c) := by
      rw [hord_map, heRat_sub]; exact hcpos
    exact ⟨c, hcV, by rw [← Place.map_map_symm eRat P, Place.ord_X_sub_C_pos_iff.mp h1]⟩
  refine ⟨⟨Z0, (hZ0_iff Z0).mpr rfl, fun P hP => (hZ0_iff P).mp hP⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    rw [(hZ0_iff Z).mp hZ]
    refine ⟨?_, ?_⟩
    · rw [Place.degree_map, Place.degree_adicOfIrreducible, natDegree_X]
    · rw [← heRat_X, Place.ord_map_apply, Place.ord_adicOfIrreducible_X_self]
  · intro P hP
    refine ⟨fun _ => ?_, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
    obtain ⟨c, hcV, rfl⟩ := htype0_char P hP
    have hne : ∀ a ∈ V0, x 0 - algebraMap E K a ≠ 0 := fun a _ h0 =>
      h.transcendental_zero ((sub_eq_zero.mp h0) ▸ isAlgebraic_algebraMap a)
    rw [hs0_prod, Place.ord_prod _ _ hne]
    have hterm : ∀ a ∈ V0, ((Place.adicOfIrreducible (irreducible_X_sub_C c)).map eRat).ord
        (x 0 - algebraMap E K a) = if a = c then 1 else 0 := by
      intro a _
      rw [← heRat_sub a, Place.ord_map_apply]
      by_cases hac : a = c
      · subst hac; simp [Place.ord_adicOfIrreducible_X_sub_C_self]
      · simp only [hac, ↓reduceIte]
        have hna : ¬Associated (X - C c) (X - C a) := fun hassoc => by
          obtain ⟨u, hu⟩ := hassoc
          have h1 := congrArg (eval c) hu
          simp at h1
          exact hac (sub_eq_zero.mp h1.symm).symm
        exact Place.ord_adicOfIrreducible_X_sub_C_of_not_associated (irreducible_X_sub_C c) hna
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' V0 c, ite_eq_left hcV]
  · intro _ r hr0; exfalso; have := Fin.eq_zero r; omega
  · intro r S hS
    have hr0 : r = 0 := Fin.eq_zero r
    subst hr0
    have hdeg1 : ∀ P ∈ S, P.degree = 1 := fun P hP => by
      obtain ⟨c, _, rfl⟩ := htype0_char P (hS P hP)
      rw [Place.degree_map, Place.degree_adicOfIrreducible, natDegree_X_sub_C]
    have hsum : ∑ P ∈ S, P.degree = S.card := by
      calc ∑ P ∈ S, P.degree = ∑ _P ∈ S, 1 := Finset.sum_congr rfl hdeg1
        _ = S.card := by simp
    rw [hsum, show min (0 - (0 : Fin 1).val) (0 : Fin 1).val = 0 from rfl, pow_zero, mul_one]
    have hsub : S ⊆ V0.image (fun c => (Place.adicOfIrreducible (irreducible_X_sub_C c)).map eRat)
      := by
      intro P hP
      obtain ⟨c, hcV, rfl⟩ := htype0_char P (hS P hP)
      exact Finset.mem_image.mpr ⟨c, hcV, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hV0_card.le)
  · rw [gsGenusBound_zero, TauCeti.genus_eq_zero_of_adjoin_eq_top htop]

/-- Cancellation witness on an opaque level-`m` tower `F₀`: every type-`r` place (`0 < r`,
`m < 2 * r`) admits `w = -x₀ r ^ 2 / x₀ (2 * r - 1 - m)` making `u - (w ^ Q + w)` integral. -/
private lemma gsTower_cancel_reg {E F₀ : Type*} [Field E] [Fintype E] [Field F₀] [Algebra E F₀]
    {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) {x₀ : Fin (m + 1) → F₀}
    (h₀ : IsGSTower E Q m x₀) (ih : GSTowerRamData h₀) (P : Place E F₀)
    (r : Fin (m + 1)) (hr0 : 0 < r.val) (hm_lt : m < 2 * r.val) (hPr : IsTypeR Q m x₀ P r) :
    x₀ (Fin.last m) ^ Q / (x₀ (Fin.last m) ^ (Q - 1) + 1) -
      ((-x₀ r ^ 2 / x₀ ⟨2 * r.val - 1 - m, by omega⟩) ^ Q +
       (-x₀ r ^ 2 / x₀ ⟨2 * r.val - 1 - m, by omega⟩)) ∈ P.integers := by
  let u : F₀ := x₀ (Fin.last m) ^ Q / (x₀ (Fin.last m) ^ (Q - 1) + 1)
  change u - ((-x₀ r ^ 2 / x₀ ⟨2 * r.val - 1 - m, by omega⟩) ^ Q +
    (-x₀ r ^ 2 / x₀ ⟨2 * r.val - 1 - m, by omega⟩)) ∈ P.integers
  obtain ⟨hpre, hs_r, _⟩ := isTypeR_ord_profile hQ h₀ hPr
  by_cases hrm : r.val = m
  · have hr_last : r = Fin.last m := Fin.ext hrm
    have hidx : (⟨2 * r.val - 1 - m, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by
      ext; dsimp; omega
    have hxr : x₀ r = x₀ (Fin.last m) := congrArg x₀ hr_last
    have hxa : x₀ ⟨2 * r.val - 1 - m, by omega⟩ = x₀ ⟨m - 1, by omega⟩ := congrArg x₀ hidx
    rw [hxr, hxa]
    have heq_m : x₀ (Fin.last m) ^ Q + x₀ (Fin.last m) =
        x₀ ⟨m - 1, by omega⟩ ^ Q / (x₀ ⟨m - 1, by omega⟩ ^ (Q - 1) + 1) := by
      have h1 := h₀.equation ⟨m - 1, by omega⟩
      have hsucc : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
      simpa [hsucc] using h1
    rw [show u = x₀ (Fin.last m) ^ Q / (x₀ (Fin.last m) ^ (Q - 1) + 1) from rfl,
      gs_cancel_first hQ hcard (h₀.coord_ne_zero hQ ⟨m - 1, by omega⟩)
        (h₀.coord_ne_zero hQ (Fin.last m)) (h₀.s_ne_zero hQ ⟨m - 1, by omega⟩)
        (h₀.s_ne_zero hQ (Fin.last m)) heq_m]
    have hprev_pos : 0 < P.ord (x₀ ⟨m - 1, by omega⟩) :=
      hPr.1 ⟨m - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have hs_prev0 : P.ord (x₀ ⟨m - 1, by omega⟩ ^ (Q - 1) + 1) = 0 :=
      ord_s_of_ord_pos hQ P hprev_pos
    have hxm_int : x₀ (Fin.last m) ∈ P.integers :=
      P.mem_integers_iff_ord_nonneg.mpr (by rw [← hr_last, hPr.2.1])
    have hprev_int : x₀ ⟨m - 1, by omega⟩ ∈ P.integers :=
      P.mem_integers_iff_ord_nonneg.mpr hprev_pos.le
    have hnum_int : x₀ (Fin.last m) * x₀ ⟨m - 1, by omega⟩ ^ (Q - 1) + x₀ (Fin.last m) ^ Q ∈
        P.integers := add_mem (mul_mem hxm_int (pow_mem hprev_int _)) (pow_mem hxm_int _)
    rw [P.mem_integers_iff_ord_nonneg]
    by_cases hnum0 : x₀ (Fin.last m) * x₀ ⟨m - 1, by omega⟩ ^ (Q - 1) + x₀ (Fin.last m) ^ Q = 0
    · rw [hnum0, zero_div, P.ord_zero]
    · rw [P.ord_div hnum0 (h₀.s_ne_zero hQ ⟨m - 1, by omega⟩), hs_prev0, sub_zero]
      exact P.mem_integers_iff_ord_nonneg.mp hnum_int
  · have hrm_lt : r.val < m := by omega
    let a_idx : Fin (m + 1) := ⟨2 * r.val - 1 - m, by omega⟩
    let b_idx : Fin (m + 1) := ⟨2 * r.val - m, by omega⟩
    let a := x₀ a_idx
    let b := x₀ b_idx
    let c := x₀ r
    let xm := x₀ (Fin.last m)
    have hneg_w : (-c ^ 2 / a) ^ Q = -(c ^ (2 * Q) / a ^ Q) := by
      rw [neg_div, neg_pow_Q_eq hQ hcard, div_pow, ← pow_mul]
    have hdecomp : u - ((-c ^ 2 / a) ^ Q + (-c ^ 2 / a)) =
        (u - xm) + (xm + c ^ 2 / b) +
        (c ^ 2 * (1 / a ^ Q + 1 / a - 1 / b) + (c ^ (2 * Q) - c ^ 2) / a ^ Q) := by
      rw [hneg_w]; ring
    change u - ((-c ^ 2 / a) ^ Q + (-c ^ 2 / a)) ∈ P.integers
    rw [hdecomp]
    have hxm_neg : P.ord xm < 0 := ((isTypeR_ord_profile hQ h₀ hPr).2.2 (Fin.last m)
      (Fin.lt_def.mpr (by simpa using hrm_lt))).1
    have hterm1 : u - xm ∈ P.integers := by
      rw [show u - xm = -(xm / (xm ^ (Q - 1) + 1)) from
        gs_u_sub_x_eq hQ (h₀.s_ne_zero hQ (Fin.last m)), P.mem_integers_iff_ord_nonneg,
        P.ord_neg, P.ord_div (h₀.coord_ne_zero hQ (Fin.last m)) (h₀.s_ne_zero hQ (Fin.last m)),
        ord_s_of_ord_neg hQ P hxm_neg]
      have : (1 : ℤ) ≤ ((Q - 1 : ℕ) : ℤ) := by omega
      nlinarith
    have hterm2 : xm + c ^ 2 / b ∈ P.integers :=
      ((ih.typeR_inv P r hr0 hPr).1 hm_lt).2 hrm_lt
    have hab_eq : b ^ Q + b = a ^ Q / (a ^ (Q - 1) + 1) := by
      have h1 := h₀.equation ⟨2 * r.val - 1 - m, by omega⟩
      have hsucc : (⟨2 * r.val - 1 - m, by omega⟩ : Fin m).succ = b_idx := by
        ext; simp [b_idx]; omega
      simpa [a, b, a_idx, hsucc] using h1
    have ha_pos : 0 < P.ord a := hPr.1 a_idx (Fin.mk_lt_mk.mpr (by omega))
    have hb_ord : P.ord b = (Q : ℤ) * P.ord a := by
      rw [hpre b_idx (Fin.mk_lt_mk.mpr (by omega)), hpre a_idx (Fin.mk_lt_mk.mpr (by omega))]
      simp only [b_idx, a_idx, show 2 * r.val - m = (2 * r.val - 1 - m) + 1 by omega, pow_succ']
      ring
    have hterm3a : c ^ 2 * (1 / a ^ Q + 1 / a - 1 / b) ∈ P.integers := by
      rw [gs_cancel_step hQ (h₀.coord_ne_zero hQ a_idx) (h₀.coord_ne_zero hQ b_idx)
        (h₀.s_ne_zero hQ a_idx) hab_eq]
      refine mul_mem (pow_mem (P.mem_integers_iff_ord_nonneg.mpr hPr.2.1.ge) 2) ?_
      rw [P.mem_integers_iff_ord_nonneg, P.ord_neg,
        P.ord_div (mul_ne_zero (pow_ne_zero _ (h₀.coord_ne_zero hQ b_idx))
          (h₀.s_ne_zero hQ a_idx))
          (pow_ne_zero Q (h₀.coord_ne_zero hQ a_idx)),
        P.ord_mul (pow_ne_zero _ (h₀.coord_ne_zero hQ b_idx)) (h₀.s_ne_zero hQ a_idx),
        P.ord_pow, P.ord_pow, ord_s_of_ord_pos hQ P ha_pos, add_zero, hb_ord]
      change 0 ≤ ((Q - 1 : ℕ) : ℤ) * ((Q : ℤ) * P.ord a) - (Q : ℤ) * P.ord a
      have : (1 : ℤ) ≤ ((Q - 1 : ℕ) : ℤ) := by omega
      have hQa : (0 : ℤ) ≤ (Q : ℤ) * P.ord a := mul_nonneg (Int.natCast_nonneg Q) ha_pos.le
      nlinarith
    have hterm3b : (c ^ (2 * Q) - c ^ 2) / a ^ Q ∈ P.integers := by
      have hfac : c ^ (2 * Q) - c ^ 2 = (c ^ Q - c) * (c ^ Q + c) := by
        rw [mul_comm, pow_mul]; ring
      have hcr_eq : c ^ Q + c = x₀ ⟨r.val - 1, by omega⟩ ^ Q /
          (x₀ ⟨r.val - 1, by omega⟩ ^ (Q - 1) + 1) := by
        have h1 := h₀.equation ⟨r.val - 1, by omega⟩
        have hsucc : (⟨r.val - 1, by omega⟩ : Fin m).succ = r := by ext; simp; omega
        simpa [c, hsucc] using h1
      rw [hfac, hcr_eq, mul_div_assoc]
      refine mul_mem (sub_mem (pow_mem (P.mem_integers_iff_ord_nonneg.mpr hPr.2.1.ge) Q)
        (P.mem_integers_iff_ord_nonneg.mpr hPr.2.1.ge)) ?_
      rw [div_div, P.mem_integers_iff_ord_nonneg]
      have hprev_pos : 0 < P.ord (x₀ ⟨r.val - 1, by omega⟩) :=
        hPr.1 ⟨r.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have hprev_ge : P.ord a ≤ P.ord (x₀ ⟨r.val - 1, by omega⟩) := by
        rw [hpre ⟨r.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)),
          hpre a_idx (Fin.mk_lt_mk.mpr (by omega))]
        have hpow_le : (Q : ℤ) ^ a_idx.val ≤ (Q : ℤ) ^ (r.val - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega)
            (show 2 * r.val - 1 - m ≤ r.val - 1 by omega)
        have h0pos : 0 < P.ord (x₀ 0) := hPr.1 0 hr0
        nlinarith
      rw [P.ord_div (pow_ne_zero Q (h₀.coord_ne_zero hQ ⟨r.val - 1, by omega⟩))
          (mul_ne_zero (h₀.s_ne_zero hQ ⟨r.val - 1, by omega⟩)
            (pow_ne_zero Q (h₀.coord_ne_zero hQ a_idx))),
        P.ord_mul (h₀.s_ne_zero hQ ⟨r.val - 1, by omega⟩)
          (pow_ne_zero Q (h₀.coord_ne_zero hQ a_idx)),
        P.ord_pow, P.ord_pow, ord_s_of_ord_pos hQ P hprev_pos, zero_add]
      nlinarith
    exact add_mem (add_mem hterm1 hterm2) (add_mem hterm3a hterm3b)

private lemma sum_biUnion_le_nat {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ x ∈ t a ∪ s.biUnion t, f x
        ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
          have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
          omega
      _ ≤ ∑ x ∈ t a, f x + ∑ i ∈ s, ∑ x ∈ t i, f x := Nat.add_le_add_left ih _

/-- Step `m → m + 1` of `GSTowerRamData`: proves the unramified cancellation witness at every
non-ramified place of level `m`, updates all invariants to level `m + 1`, and applies Hurwitz. -/
private theorem gsTowerRamData_succ {E K : Type*} [Field E] [Fintype E]
    [Field K] [Algebra E K] {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 2) → K} (h : IsGSTower E Q (m + 1) x)
    (ih : GSTowerRamData (h.isGSTower_prefix ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)) :
    GSTowerRamData h := by
  classical
  let km : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
  let K₀ := h.level km
  let x₀ : Fin (m + 1) → K₀ := h.prefixCoord km
  have h₀ : IsGSTower E Q m x₀ := h.isGSTower_prefix km
  have hih : GSTowerRamData h₀ := ih
  have hgen : K₀⟮x (Fin.last (m + 1))⟯ = ⊤ := h.adjoin_last_over_prev
  have hFF₀ : IsFunctionField E K₀ := h₀.isFunctionField hQ hcard
  have hex₀ : IsIntegrallyClosedIn E K₀ := h₀.isIntegrallyClosedIn hQ hcard
  let u : K₀ := x₀ (Fin.last m) ^ Q / (x₀ (Fin.last m) ^ (Q - 1) + 1)
  have hy_eq : x (Fin.last (m + 1)) ^ Q + x (Fin.last (m + 1)) = algebraMap K₀ K u :=
    h.equation_last_prefixCoord
  obtain ⟨V_fintype, hV_card, hV_alg, hV_poly⟩ := map_gsSubgroup_props (F := K₀) hQ hcard
  let V : AddSubgroup K₀ := (gsSubgroup E Q hQ hcard).map (algebraMap E K₀).toAddMonoidHom
  let _ : Fintype V := V_fintype
  have hyV : aeval (x (Fin.last (m + 1))) V.additivePolynomial = algebraMap K₀ K u := by
    rw [hV_poly, map_add, map_pow, aeval_X]; exact hy_eq
  have hfd : FiniteDimensional K₀ K := V.finiteDimensional_of_aeval_additivePolynomial_eq hyV hgen
  have hPinf_u : (h₀.inftyPlace hQ hcard).ord u = -1 := by
    have hxm : (h₀.inftyPlace hQ hcard).ord (x₀ (Fin.last m)) = -1 := by
      simpa [Fin.last] using h₀.ord_inftyPlace hQ hcard (Fin.last m)
    rw [ord_u_of_ord_neg hQ _ (by omega) (h₀.s_ne_zero hQ (Fin.last m)), hxm]
  have hfin_step : Module.finrank K₀ K = Q := by
    refine (TauCeti.finrank_eq_card_of_exists_reduced_additivePolynomial_pole V
      hFF₀ hV_alg hgen hyV (h₀.inftyPlace hQ hcard) ⟨0, by
        rw [hV_poly, map_add, map_pow, aeval_X, zero_pow (by omega : Q ≠ 0), add_zero, sub_zero,
          hPinf_u]; omega, by
        rw [hV_poly, map_add, map_pow, aeval_X, zero_pow (by omega : Q ≠ 0), add_zero, sub_zero,
          hPinf_u]; simp⟩).trans hV_card
  have hres_ord : ∀ (P' : Place E K) (i : Fin (m + 1)),
      P'.ord (x i.castSucc) = Place.ramificationIdx K₀ P' * (P'.restrict E K₀).ord (x₀ i) := by
    intro P' i
    have h1 : x i.castSucc = algebraMap K₀ K (x₀ i) := rfl
    rw [h1, Place.ord_algebraMap_restrict E K₀ P']
  have hres_s_ord : ∀ (P' : Place E K) (i : Fin (m + 1)),
      P'.ord (x i.castSucc ^ (Q - 1) + 1) =
        Place.ramificationIdx K₀ P' * (P'.restrict E K₀).ord (x₀ i ^ (Q - 1) + 1) := by
    intro P' i
    have h1 : x i.castSucc ^ (Q - 1) + 1 = algebraMap K₀ K (x₀ i ^ (Q - 1) + 1) := rfl
    rw [h1, Place.ord_algebraMap_restrict E K₀ P']
  have hord_u_ram : ∀ P : Place E K₀,
      (P = h₀.inftyPlace hQ hcard ∨
       IsTypeR Q m x₀ P 0 ∨
       ∃ r : Fin (m + 1), 0 < r.val ∧ 2 * r.val ≤ m ∧ IsTypeR Q m x₀ P r) →
      P.ord u = -1 := by
    intro P hP
    rcases hP with rfl | h0 | ⟨r, hr0, h2r, hPr⟩
    · exact hPinf_u
    · by_cases hm0 : m = 0
      · subst hm0
        rw [show u = x₀ 0 ^ Q / (x₀ 0 ^ (Q - 1) + 1) from rfl,
          P.ord_div (pow_ne_zero Q (h₀.coord_ne_zero hQ 0)) (h₀.s_ne_zero hQ 0),
          P.ord_pow, h0.2.1, (hih.type0_ord P h0).1 rfl]
        ring
      · have hxm : P.ord (x₀ (Fin.last m)) = -1 := (hih.type0_ord P h0).2 (Nat.pos_of_ne_zero hm0)
        rw [ord_u_of_ord_neg hQ P (by omega) (h₀.s_ne_zero hQ (Fin.last m)), hxm]
    · have hxm : P.ord (x₀ (Fin.last m)) = -1 := (hih.typeR_inv P r hr0 hPr).2 h2r
      rw [ord_u_of_ord_neg hQ P (by omega) (h₀.s_ne_zero hQ (Fin.last m)), hxm]
  let S_ram_set : Set (Place E K₀) :=
    {P | P = h₀.inftyPlace hQ hcard ∨ IsTypeR Q m x₀ P 0 ∨
      ∃ r : Fin (m + 1), 0 < r.val ∧ 2 * r.val ≤ m ∧ IsTypeR Q m x₀ P r}
  have hS_ram_fin : S_ram_set.Finite :=
    (Place.finite_setOf_ord_neg hFF₀ u).subset fun P hP => by
      change P.ord u < 0
      rw [hord_u_ram P hP]
      norm_num
  let S_ram : Finset (Place E K₀) := hS_ram_fin.toFinset
  have hS_ram_mem : ∀ P : Place E K₀, P ∈ S_ram ↔ P ∈ S_ram_set := fun P =>
    Set.Finite.mem_toFinset hS_ram_fin
  have hS_ram_deg : ∑ P ∈ S_ram, P.degree ≤ Q ^ (m / 2 + 1) := by
    let S_type (r : Fin (m + 1)) : Finset (Place E K₀) := S_ram.filter fun P => IsTypeR Q m x₀ P r
    let idxSet : Finset (Fin (m + 1)) := Finset.univ.filter fun r => 2 * r.val ≤ m
    have hcov : S_ram ⊆ insert (h₀.inftyPlace hQ hcard) (idxSet.biUnion S_type) := by
      intro P hP
      rw [hS_ram_mem] at hP
      rcases hP with rfl | h0 | ⟨r, _, h2r, hPr⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
           Finset.mem_filter.mpr ⟨(hS_ram_mem P).mpr (Or.inr (Or.inl h0)), h0⟩⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2r⟩,
           Finset.mem_filter.mpr ⟨(hS_ram_mem P).mpr (Or.inr (Or.inr ⟨r, by omega, h2r, hPr⟩)),
             hPr⟩⟩)
    have hle_ins : ∑ P ∈ insert (h₀.inftyPlace hQ hcard) (idxSet.biUnion S_type), P.degree ≤
        (h₀.inftyPlace hQ hcard).degree + ∑ P ∈ idxSet.biUnion S_type, P.degree := by
      by_cases hmem : h₀.inftyPlace hQ hcard ∈ idxSet.biUnion S_type
      · rw [Finset.insert_eq_of_mem hmem]; exact Nat.le_add_left _ _
      · rw [Finset.sum_insert hmem]
    have hle1 : ∑ P ∈ S_ram, P.degree ≤
        (h₀.inftyPlace hQ hcard).degree + ∑ r ∈ idxSet, ∑ P ∈ S_type r, P.degree := by
      calc ∑ P ∈ S_ram, P.degree
          ≤ ∑ P ∈ insert (h₀.inftyPlace hQ hcard) (idxSet.biUnion S_type), P.degree :=
            Finset.sum_le_sum_of_subset hcov
        _ ≤ (h₀.inftyPlace hQ hcard).degree + ∑ P ∈ idxSet.biUnion S_type, P.degree := hle_ins
        _ ≤ (h₀.inftyPlace hQ hcard).degree + ∑ r ∈ idxSet, ∑ P ∈ S_type r, P.degree :=
            Nat.add_le_add_left (sum_biUnion_le_nat idxSet S_type Place.degree) _
    have htype_le : ∀ r ∈ idxSet, ∑ P ∈ S_type r, P.degree ≤ (Q - 1) * Q ^ r.val := by
      intro r hr
      have h2r : 2 * r.val ≤ m := (Finset.mem_filter.mp hr).2
      have hmin : min (m - r.val) r.val = r.val := Nat.min_eq_right (by omega)
      have := hih.typeR_deg_sum r (S_type r) fun P hP => (Finset.mem_filter.mp hP).2
      rwa [hmin] at this
    have hidx_sum : ∑ r ∈ idxSet, (Q - 1) * Q ^ r.val =
        ∑ k ∈ Finset.range (m / 2 + 1), (Q - 1) * Q ^ k := by
      refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_range]
        have := (Finset.mem_filter.mp hr).2; omega
      · intro r₁ _ r₂ _ heq; exact Fin.ext heq
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      · intro _ _; rfl
    have hgeom : 1 + ∑ k ∈ Finset.range (m / 2 + 1), (Q - 1) * Q ^ k = Q ^ (m / 2 + 1) := by
      have haux : ∀ n : ℕ, 1 + ∑ k ∈ Finset.range n, (Q - 1) * Q ^ k = Q ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ← Nat.add_assoc, ihn, pow_succ]
          have h1 : 1 ≤ Q := by omega
          zify [h1]; ring
      exact haux (m / 2 + 1)
    calc ∑ P ∈ S_ram, P.degree
        ≤ (h₀.inftyPlace hQ hcard).degree + ∑ r ∈ idxSet, ∑ P ∈ S_type r, P.degree := hle1
      _ ≤ 1 + ∑ r ∈ idxSet, (Q - 1) * Q ^ r.val := by
          rw [h₀.degree_inftyPlace hQ hcard]
          exact Nat.add_le_add_left (Finset.sum_le_sum htype_le) _
      _ = 1 + ∑ k ∈ Finset.range (m / 2 + 1), (Q - 1) * Q ^ k := by rw [hidx_sum]
      _ = Q ^ (m / 2 + 1) := hgeom
  have hreg_out : ∀ P ∉ S_ram, ∃ w : K₀, u - (w ^ Q + w) ∈ P.integers := by
    intro P hP
    rw [hS_ram_mem] at hP
    rcases place_dichotomy hQ h₀ P with hneg | hreg0 | hallpos | ⟨r, hPr⟩
    · exact absurd (Or.inl (h₀.eq_inftyPlace_of_ord_zero_neg hQ hcard hneg)) hP
    · refine ⟨0, ?_⟩
      rw [zero_pow (by omega : Q ≠ 0), add_zero, sub_zero, P.mem_integers_iff_ord_nonneg,
        P.ord_div (pow_ne_zero Q (h₀.coord_ne_zero hQ (Fin.last m)))
          (h₀.s_ne_zero hQ (Fin.last m)),
        P.ord_pow, (hreg0 (Fin.last m)).1, (hreg0 (Fin.last m)).2]
      norm_num
    · refine ⟨0, ?_⟩
      rw [zero_pow (by omega : Q ≠ 0), add_zero, sub_zero, P.mem_integers_iff_ord_nonneg,
        ord_u_of_ord_pos hQ P (hallpos (Fin.last m)) (h₀.s_ne_zero hQ (Fin.last m))]
      exact mul_nonneg (Int.natCast_nonneg Q) (hallpos (Fin.last m)).le
    · by_cases hr0 : r.val = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        exact absurd (Or.inr (Or.inl (hr_eq ▸ hPr))) hP
      · by_cases h2r : 2 * r.val ≤ m
        · exact absurd (Or.inr (Or.inr ⟨r, by omega, h2r, hPr⟩)) hP
        · exact ⟨-x₀ r ^ 2 / x₀ ⟨2 * r.val - 1 - m, by omega⟩,
            gsTower_cancel_reg hQ hcard h₀ hih P r (by omega) (by omega) hPr⟩
  have hgenus : TauCeti.genus E K ≤ gsGenusBound Q (m + 1) := by
    have hS_ne : S_ram.Nonempty := ⟨h₀.inftyPlace hQ hcard, (hS_ram_mem _).mpr (Or.inl rfl)⟩
    have hH := gsStep_hurwitz_simple_poles hQ hcard hFF₀ hex₀ hgen hy_eq S_ram hS_ne
      (fun P hP => hord_u_ram P ((hS_ram_mem P).mp hP)) hreg_out
    have hstep := gsGenusBound_step Q m hQ
    have hih_g : (TauCeti.genus E K₀ : ℤ) ≤ (gsGenusBound Q m : ℤ) :=
      Int.ofNat_le.mpr hih.genus_le
    have hdeg_z : ∑ P ∈ S_ram, (P.degree : ℤ) ≤ (Q : ℤ) ^ (m / 2 + 1) := by
      exact_mod_cast hS_ram_deg
    have hterm_g : (Q : ℤ) * (2 * (TauCeti.genus E K₀ : ℤ) - 2) ≤
        (Q : ℤ) * (2 * (gsGenusBound Q m : ℤ) - 2) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg Q)
    have hterm_d : 2 * ((Q : ℤ) - 1) * ∑ P ∈ S_ram, (P.degree : ℤ) ≤
        2 * ((Q : ℤ) - 1) * (Q : ℤ) ^ (m / 2 + 1) :=
      Int.mul_le_mul_of_nonneg_left hdeg_z (by omega)
    have hbound : 2 * (TauCeti.genus E K : ℤ) - 2 ≤ 2 * (gsGenusBound Q (m + 1) : ℤ) - 2 := by
      rw [hH, hstep]
      exact add_le_add hterm_g hterm_d
    omega
  obtain ⟨Z₀, hZ₀_all, hZ₀_uniq⟩ := hih.zero_uniq
  obtain ⟨hZ₀_deg, hZ₀_ord0⟩ := hih.zero_props Z₀ hZ₀_all
  have hZ₀_u : 0 < Z₀.ord u := by
    rw [ord_u_of_ord_pos hQ Z₀ (hZ₀_all (Fin.last m)) (h₀.s_ne_zero hQ (Fin.last m))]
    exact mul_pos (Int.natCast_pos.mpr (by omega)) (hZ₀_all (Fin.last m))
  obtain ⟨hZ₁_uniq, hZ₀_lift, hZ₀_type_deg⟩ :=
    gsStep_zero_kummer hQ hcard hFF₀ hfin_step hgen hy_eq Z₀ hZ₀_deg hZ₀_u
  have hzero_iff : ∀ P' : Place E K,
      (∀ i : Fin (m + 2), 0 < P'.ord (x i)) ↔
        P'.restrict E K₀ = Z₀ ∧ 0 < P'.ord (x (Fin.last (m + 1))) := by
    intro P'
    constructor
    · intro hall
      have hres_all : ∀ i : Fin (m + 1), 0 < (P'.restrict E K₀).ord (x₀ i) := by
        intro i
        have h1 := hall i.castSucc
        rw [hres_ord P' i] at h1
        have hpos : (0 : ℤ) < Place.ramificationIdx K₀ P' :=
          Int.natCast_pos.mpr (Place.ramificationIdx_pos K₀ P')
        exact pos_of_mul_pos_right h1 hpos.le
      exact ⟨hZ₀_uniq (P'.restrict E K₀) hres_all, hall (Fin.last (m + 1))⟩
    · rintro ⟨hres, hlast⟩ i
      by_cases hi : i.val < m + 1
      · have heq : i = (⟨i.val, hi⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        rw [heq, hres_ord, hres]
        have hpos : (0 : ℤ) < Place.ramificationIdx K₀ P' :=
          Int.natCast_pos.mpr (Place.ramificationIdx_pos K₀ P')
        exact mul_pos hpos (hZ₀_all ⟨i.val, hi⟩)
      · have hlast_eq : i = Fin.last (m + 1) := Fin.ext (by simp; omega)
        rw [hlast_eq]; exact hlast
  have hres_typeR : ∀ (P' : Place E K) (r : Fin (m + 1)),
      IsTypeR Q (m + 1) x P' r.castSucc → IsTypeR Q m x₀ (P'.restrict E K₀) r := by
    intro P' r hPr
    have hpos : (0 : ℤ) < Place.ramificationIdx K₀ P' :=
      Int.natCast_pos.mpr (Place.ramificationIdx_pos K₀ P')
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · have h1 := hPr.1 i.castSucc (Fin.lt_def.mpr hi)
      rw [hres_ord] at h1
      exact pos_of_mul_pos_right h1 hpos.le
    · have h1 := hPr.2.1; rw [hres_ord] at h1
      exact (mul_eq_zero.mp h1).resolve_left hpos.ne'
    · have h1 := hPr.2.2; rw [hres_s_ord] at h1
      exact pos_of_mul_pos_right h1 hpos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, hgenus⟩
  · obtain ⟨Z₁, hZ₁, hZ₁u⟩ := hZ₁_uniq
    exact ⟨Z₁, (hzero_iff Z₁).mpr hZ₁, fun P' hP' => hZ₁u P' ((hzero_iff P').mp hP')⟩
  · intro Z hZ
    obtain ⟨hres, _⟩ := (hzero_iff Z).mp hZ
    obtain ⟨hdeg1, hram1⟩ := hZ₀_lift Z hres
    refine ⟨hdeg1, ?_⟩
    have h1 := hres_ord Z 0
    rw [hram1, hres, hZ₀_ord0] at h1
    simpa using h1
  · intro P' hP'0
    refine ⟨fun h0 => absurd h0 (Nat.succ_ne_zero m), fun _ => ?_⟩
    have hres0 : IsTypeR Q m x₀ (P'.restrict E K₀) 0 := hres_typeR P' 0 hP'0
    have hu_neg1 : (P'.restrict E K₀).ord u = -1 := hord_u_ram _ (Or.inr (Or.inl hres0))
    exact ((gsStep_totallyRamified_of_ord_neg_one hQ hcard hgen hy_eq hu_neg1).1 P' rfl).1
  · intro P' r hr0 hPr
    by_cases hrm : r.val = m + 1
    · have hres_all : ∀ i : Fin (m + 1), 0 < (P'.restrict E K₀).ord (x₀ i) := by
        intro i
        have h1 := hPr.1 i.castSucc (Fin.lt_def.mpr (by simp; omega))
        rw [hres_ord] at h1
        have hpos : (0 : ℤ) < Place.ramificationIdx K₀ P' :=
          Int.natCast_pos.mpr (Place.ramificationIdx_pos K₀ P')
        exact pos_of_mul_pos_right h1 hpos.le
      have hresZ : P'.restrict E K₀ = Z₀ := hZ₀_uniq _ hres_all
      have hram1 : Place.ramificationIdx K₀ P' = 1 := (hZ₀_lift P' hresZ).2
      refine ⟨fun _ => ⟨?_, fun hlt => absurd hlt (by omega)⟩, fun hge => by omega⟩
      have h1 := hres_ord P' 0
      rw [hram1, hresZ, hZ₀_ord0] at h1
      simpa using h1
    · let r₀ : Fin (m + 1) := ⟨r.val, by omega⟩
      have hr_eq : r = r₀.castSucc := Fin.ext rfl
      have hresR : IsTypeR Q m x₀ (P'.restrict E K₀) r₀ := hres_typeR P' r₀ (hr_eq ▸ hPr)
      by_cases h2r : 2 * r.val ≤ m
      · have hu_neg1 : (P'.restrict E K₀).ord u = -1 :=
          hord_u_ram _ (Or.inr (Or.inr ⟨r₀, hr0, h2r, hresR⟩))
        refine ⟨fun hlt => by omega, fun _ =>
          ((gsStep_totallyRamified_of_ord_neg_one hQ hcard hgen hy_eq hu_neg1).1 P' rfl).1⟩
      · have hr₀_val : r₀.val = r.val := rfl
        have hreg := gsTower_cancel_reg hQ hcard h₀ hih (P'.restrict E K₀) r₀
          (by omega) (by omega) hresR
        obtain ⟨hram1, hint_w⟩ := gsStep_unramified_of_exists_reg hQ hcard hgen hy_eq P' hreg
        have hord0 : P'.ord (x 0) = 1 := by
          have h1 := hres_ord P' 0
          rw [hram1, ((hih.typeR_inv (P'.restrict E K₀) r₀ (by omega) hresR).1 (by omega)).1] at h1
          simpa using h1
        refine ⟨fun _ => ⟨hord0, fun _ => ?_⟩, fun hge => ?_⟩
        · have hidx_eq : 2 * r.val - (m + 1) = 2 * r₀.val - 1 - m := by dsimp [r₀]; omega
          have hcast : x (Fin.last (m + 1)) + x r ^ 2 / x ⟨2 * r.val - (m + 1), by omega⟩ =
              x (Fin.last (m + 1)) -
                algebraMap K₀ K (-x₀ r₀ ^ 2 / x₀ ⟨2 * r₀.val - 1 - m, by omega⟩) := by
            have hxr : x r = algebraMap K₀ K (x₀ r₀) := rfl
            have hxa : x ⟨2 * r.val - (m + 1), by omega⟩ =
                algebraMap K₀ K (x₀ ⟨2 * r₀.val - 1 - m, by omega⟩) := by
              change x ⟨2 * r.val - (m + 1), by omega⟩ = x ⟨2 * r₀.val - 1 - m, by omega⟩
              congr 1; exact Fin.ext hidx_eq
            rw [hxr, hxa, map_div₀, map_neg, map_pow, neg_div, sub_neg_eq_add]
          rw [hcast]; exact hint_w
        · -- Boundary `2 * r.val = m + 1`: compute `P'.ord (x (Fin.last (m + 1))) = -1`.
          have h2r_eq : 2 * r.val = m + 1 := by omega
          obtain ⟨_, hs_r, hpost⟩ := isTypeR_ord_profile hQ h hPr
          have hlast_gt : r < Fin.last (m + 1) := Fin.lt_def.mpr (by simp; omega)
          have hmul := (hpost (Fin.last (m + 1)) hlast_gt).2
          rw [hs_r hr0, hord0, mul_one] at hmul
          have hexp : (Fin.last (m + 1)).val - r.val = r.val := by simp; omega
          rw [hexp] at hmul
          have hQr_ne : ((Q : ℤ) ^ r.val) ≠ 0 := pow_ne_zero _ (by omega)
          exact mul_left_cancel₀ hQr_ne (by simpa using hmul)
  · intro r S' hS'
    by_cases hrm : r.val = m + 1
    · have hmin : min (m + 1 - r.val) r.val = 0 := by omega
      rw [hmin, pow_zero, mul_one]
      refine hZ₀_type_deg S' fun P' hP' => ?_
      have hPr := hS' P' hP'
      have hres_all : ∀ i : Fin (m + 1), 0 < (P'.restrict E K₀).ord (x₀ i) := by
        intro i
        have h1 := hPr.1 i.castSucc (Fin.lt_def.mpr (by simp; omega))
        rw [hres_ord] at h1
        have hpos : (0 : ℤ) < Place.ramificationIdx K₀ P' :=
          Int.natCast_pos.mpr (Place.ramificationIdx_pos K₀ P')
        exact pos_of_mul_pos_right h1 hpos.le
      have hr_last : r = Fin.last (m + 1) := Fin.ext hrm
      exact ⟨hZ₀_uniq _ hres_all, hr_last ▸ hPr.2.1, hr_last ▸ hPr.2.2⟩
    · let r₀ : Fin (m + 1) := ⟨r.val, by omega⟩
      have hr₀_val : r₀.val = r.val := rfl
      have hr_eq : r = r₀.castSucc := Fin.ext rfl
      let S₀ : Finset (Place E K₀) := S'.image fun P' => P'.restrict E K₀
      have hS₀ : ∀ P ∈ S₀, IsTypeR Q m x₀ P r₀ := by
        intro P hP
        obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
        exact hres_typeR P' r₀ (hr_eq ▸ hS' P' hP')
      have hmap : ∀ P' ∈ S', P'.restrict E K₀ ∈ S₀ := fun P' hP' =>
        Finset.mem_image.mpr ⟨P', hP', rfl⟩
      by_cases h2r : 2 * r.val ≤ m
      · have huS : ∀ P ∈ S₀, P.ord u = -1 := fun P hP => by
          by_cases hr0 : r₀.val = 0
          · have hr0' : r₀ = 0 := Fin.ext hr0
            exact hord_u_ram P (Or.inr (Or.inl (hr0' ▸ hS₀ P hP)))
          · exact hord_u_ram P (Or.inr (Or.inr ⟨r₀, by omega, by omega, hS₀ P hP⟩))
        have h1 := sum_degree_over_totallyRamified_le hQ hcard hgen hy_eq S₀ huS S' hmap
        have h2 := hih.typeR_deg_sum r₀ S₀ hS₀
        have hm1 : min (m - r₀.val) r₀.val = r₀.val := Nat.min_eq_right (by omega)
        have hm2 : min (m + 1 - r.val) r.val = r.val := Nat.min_eq_right (by omega)
        rw [hm1] at h2; rw [hm2]
        exact h1.trans h2
      · have h1 := sum_degree_over_le S₀ S' hmap
        rw [hfin_step] at h1
        have h2 := hih.typeR_deg_sum r₀ S₀ hS₀
        have hm1 : min (m - r₀.val) r₀.val = m - r₀.val := Nat.min_eq_left (by omega)
        have hm2 : min (m + 1 - r.val) r.val = m - r₀.val + 1 := by
          have : m + 1 - r.val ≤ r.val := by omega
          rw [Nat.min_eq_left this]; dsimp [r₀]; omega
        rw [hm1] at h2; rw [hm2, pow_succ]
        calc ∑ P' ∈ S', P'.degree
            ≤ Q * ∑ P ∈ S₀, P.degree := h1
          _ ≤ Q * ((Q - 1) * Q ^ (m - r₀.val)) := Nat.mul_le_mul_left Q h2
          _ = (Q - 1) * (Q ^ (m - r₀.val) * Q) := by ring

private theorem gsTowerRamData {E : Type*} [Field E] [Fintype E]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) :
    ∀ {m : ℕ} {K : Type*} [Field K] [Algebra E K] {x : Fin (m + 1) → K}
      (h : IsGSTower E Q m x), GSTowerRamData h
  | 0, _, _, _, _, h => gsTowerRamData_zero hQ hcard h
  | m + 1, _, _, _, _, h =>
    gsTowerRamData_succ hQ hcard h
      (gsTowerRamData hQ hcard
        (h.isGSTower_prefix ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩))

end GenusProof

namespace IsGSTower

/-- **Genus upper bound of the second Garcia–Stichtenoth tower:** at level `m`,
`genus E K ≤ (Q ^ (m / 2 + 1) - 1) * (Q ^ (m / 2) - 1)` when `m` is even and
`genus E K ≤ (Q ^ (m / 2 + 1) - 1) ^ 2` when `m` is odd. -/
theorem genus_le {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    TauCeti.genus E K ≤
      if m % 2 = 0 then (Q ^ (m / 2 + 1) - 1) * (Q ^ (m / 2) - 1)
      else (Q ^ (m / 2 + 1) - 1) ^ 2 := by
  classical
  exact (gsTowerRamData hQ hcard h).genus_le

/-- **Strict genus bound of the second Garcia–Stichtenoth tower:** `genus E K < Q ^ (m + 1)`. -/
theorem genus_lt {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    TauCeti.genus E K < Q ^ (m + 1) := by
  classical
  exact lt_of_le_of_lt (gsTowerRamData hQ hcard h).genus_le (gsGenusBound_lt Q m hQ)

end IsGSTower

end PaperLib.FieldTheory
