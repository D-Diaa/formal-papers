/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Polynomial.RootLocation
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Data.List.SignVariations
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.RuleOfSigns
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Data.List.SignVariations

/-!
# Descartes's Rule of Signs, VCA Möbius Isolation, Cauchy–Fujiwara Bounds, and Mahler Separation

This module develops four classical pillars of real and complex polynomial root isolation and
quantitative root location unconditionally under standard Lean axioms:

1. **Descartes's Rule of Signs (upper bound and parity)**:
   `PaperLib.Data.Real.Descartes.descartesSignVariations` counts coefficient sign variations of a
   real polynomial $p \in \mathbb{R}[X]$ via `List.signVariations`. We establish its algebraic
   invariance properties (negation, nonzero scaling, multiplication by $X^m$, coefficient reversal,
   degree bound, nonnegativity vanishing, and endpoint-sign parity) and prove
   `PaperLib.Data.Real.Descartes.descartes_posRealRoots_le_parity_signVariations`:
   the positive real root count with multiplicity satisfies $r_+(p) \le V(p)$ with $V(p) - r_+(p)$
   even, together with the negative-root counterpart via $p(-X)$.
2. **Vincent–Collins–Akritas (VCA) Möbius interval transformation**:
   `PaperLib.Data.Real.Descartes.vcaMobiusPoly a b p` maps the open interval $(a, b)$ bijectively
   to $(0, \infty)$ via $t \mapsto (a + b t)/(1 + t)$, yielding the zero-variation exclusion
   certificate `PaperLib.Data.Real.Descartes.no_root_Ioo_of_vcaMobiusPoly_signVariations_eq_zero`
   and the one-variation simple-root isolation certificate:
`PaperLib.Data.Real.Descartes.existsUnique_simple_root_Ioo_of_vcaMobiusPoly_signVariations_eq_one`.
3. **Cauchy and Fujiwara root-modulus upper bounds**:
   `PaperLib.Data.Real.Descartes.cauchyRootBound` over any normed field $K$, its proof
   `PaperLib.Data.Real.Descartes.norm_le_cauchyRootBound`, and the combined minimum bound
   `PaperLib.Data.Real.Descartes.cauchyFujiwara_rootModulus_upperBound` extending
   `Polynomial.fujiwaraBound`.
4. **Hadamard's inequality and Mahler's discriminant root-separation lower bound**:
   `PaperLib.Data.Real.Descartes.polyDiscriminant`, Hadamard's inequality
   `PaperLib.Data.Real.Descartes.hadamard_det_sq_le_prod_sum_norm_sq` via Euclidean Gram
   determinants (`TauCeti`), Mahler's separation bound
   `PaperLib.Data.Real.Descartes.mignotteMahler_minimumRootSeparation_lowerBound`, and Mignotte's
   $\ell^2$-norm corollary
   `PaperLib.Data.Real.Descartes.mignotte_l2_minimumRootSeparation_lowerBound`.

## Main definitions

- `PaperLib.Data.Real.Descartes.descartesSignVariations`,
  `PaperLib.Data.Real.Descartes.posRealRootCount`,
  `PaperLib.Data.Real.Descartes.negRealRootCount`
- `PaperLib.Data.Real.Descartes.vcaMobiusPoly`
- `PaperLib.Data.Real.Descartes.cauchyRootBound`
- `PaperLib.Data.Real.Descartes.polyDiscriminant`

## Main results

- `PaperLib.Data.Real.Descartes.descartes_posRealRoots_le_parity_signVariations`,
  `PaperLib.Data.Real.Descartes.descartes_negRealRoots_le_parity_signVariations`
- `PaperLib.Data.Real.Descartes.no_root_Ioo_of_vcaMobiusPoly_signVariations_eq_zero`,
  `PaperLib.Data.Real.Descartes.existsUnique_simple_root_Ioo_of_vcaMobiusPoly_signVariations_eq_one`
- `PaperLib.Data.Real.Descartes.norm_le_cauchyRootBound`,
  `PaperLib.Data.Real.Descartes.cauchyFujiwara_rootModulus_upperBound`
- `PaperLib.Data.Real.Descartes.hadamard_det_sq_le_prod_sum_norm_sq`,
  `PaperLib.Data.Real.Descartes.mignotteMahler_minimumRootSeparation_lowerBound`,
  `PaperLib.Data.Real.Descartes.mignotte_l2_minimumRootSeparation_lowerBound`

## References

* [S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu2006] (2006),
  2nd ed., Springer-Verlag, Chapters 2 and 10, ISBN 978-3-540-33098-1,
  doi:10.1007/3-540-33099-2.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), 2nd ed., Cambridge University Press,
  Theorem 7.8.1.
* K. Mahler, *An inequality for the discriminant of a polynomial* (1964), Michigan Math. J.
-/

public section

namespace PaperLib.Data.Real.Descartes

open Polynomial
open scoped NNReal

/-! ### Part I: Coefficient Sign Variations and Descartes's Rule of Signs -/

/-- Number of sign variations $V(p)$ in the coefficient sequence
$(a_0, a_1, \dots, a_{\deg^+ p})$ of a real polynomial $p \in \mathbb{R}[X]$, ignoring zeros. -/
noncomputable def descartesSignVariations (p : ℝ[X]) : ℕ :=
  List.signVariations ((List.range (p.natDegree + 1)).map p.coeff)

/-- Definitional unfolding of `descartesSignVariations`. -/
theorem descartesSignVariations_def (p : ℝ[X]) :
    descartesSignVariations p =
      List.signVariations ((List.range (p.natDegree + 1)).map p.coeff) := by rfl

/-- Number of strictly positive real roots of $p \in \mathbb{R}[X]$, counted with multiplicity. -/
noncomputable def posRealRootCount (p : ℝ[X]) : ℕ :=
  (p.roots.filter (0 < ·)).card

/-- Definitional unfolding of `posRealRootCount`. -/
theorem posRealRootCount_def (p : ℝ[X]) :
    posRealRootCount p = (p.roots.filter (0 < ·)).card := by rfl

/-- Number of strictly negative real roots of $p \in \mathbb{R}[X]$, counted with multiplicity. -/
noncomputable def negRealRootCount (p : ℝ[X]) : ℕ :=
  (p.roots.filter (· < 0)).card

/-- Definitional unfolding of `negRealRootCount`. -/
theorem negRealRootCount_def (p : ℝ[X]) :
    negRealRootCount p = (p.roots.filter (· < 0)).card := by rfl

private lemma descartesSignVariations_eq_signVariations (p : ℝ[X]) :
    descartesSignVariations p = p.signVariations := by
  by_cases hp : p = 0
  · subst hp; simp [descartesSignVariations_def]
  · rw [descartesSignVariations_def, Polynomial.signVariations,
      Polynomial.coeffList_of_ne_zero hp, List.map_reverse, List.signVariations_reverse]

/-- The zero polynomial has zero sign variations. -/
@[simp, grind =]
theorem descartesSignVariations_zero : descartesSignVariations 0 = 0 := by
  simp [descartesSignVariations_eq_signVariations]

/-- Every constant polynomial has zero sign variations. -/
@[simp, grind =]
theorem descartesSignVariations_C (a : ℝ) : descartesSignVariations (C a) = 0 := by
  rw [descartesSignVariations_eq_signVariations, ← Polynomial.monomial_zero_left]
  exact Polynomial.signVariations_monomial 0 a

/-- Negating a polynomial preserves its sign variations. -/
@[simp, grind =]
theorem descartesSignVariations_neg (p : ℝ[X]) :
    descartesSignVariations (-p) = descartesSignVariations p := by
  simp [descartesSignVariations_eq_signVariations]

/-- Multiplying a polynomial by a nonzero real constant preserves its sign variations. -/
theorem descartesSignVariations_C_mul {a : ℝ} (ha : a ≠ 0) (p : ℝ[X]) :
    descartesSignVariations (C a * p) = descartesSignVariations p := by
  rw [descartesSignVariations_eq_signVariations, descartesSignVariations_eq_signVariations]
  exact Polynomial.signVariations_C_mul p ha

private lemma signVariations_replicate_zero_append (m : ℕ) (l : List ℝ) :
    List.signVariations (List.replicate m 0 ++ l) = List.signVariations l := by
  induction m with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.signVariations_zero_cons, ih]

private lemma signVariations_append_replicate_zero (l : List ℝ) (m : ℕ) :
    List.signVariations (l ++ List.replicate m 0) = List.signVariations l := by
  rw [← List.signVariations_reverse, List.reverse_append, List.reverse_replicate,
    signVariations_replicate_zero_append, List.signVariations_reverse]

/-- Multiplying a polynomial by $X^m$ preserves its sign variations. -/
theorem descartesSignVariations_mul_X_pow (p : ℝ[X]) (m : ℕ) :
    descartesSignVariations (p * X ^ m) = descartesSignVariations p := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [descartesSignVariations_def, descartesSignVariations_def,
      Polynomial.natDegree_mul_X_pow m hp, add_comm p.natDegree m, add_assoc,
      List.range_add, List.map_append, List.map_map]
    have hzero : (List.range m).map (p * X ^ m).coeff = List.replicate m 0 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      rw [Polynomial.coeff_mul_X_pow']
      exact ite_eq_right_iff.mpr fun h ↦ absurd (List.mem_range.mp hk) (not_lt.mpr h)
    have hshift : (List.range (p.natDegree + 1)).map ((p * X ^ m).coeff ∘ (m + ·)) =
        (List.range (p.natDegree + 1)).map p.coeff :=
      List.map_congr_left fun k _ ↦ by
        simp [Function.comp_apply, add_comm m k, Polynomial.coeff_mul_X_pow]
    rw [hzero, hshift, signVariations_replicate_zero_append]

/-- Reversing the coefficients of a polynomial preserves its sign variations. -/
theorem descartesSignVariations_reverse (p : ℝ[X]) :
    descartesSignVariations p.reverse = descartesSignVariations p := by
  by_cases hp : p = 0
  · subst hp; simp
  · set d := p.natDegree
    set t := p.natTrailingDegree
    have htd : t ≤ d := Polynomial.natTrailingDegree_le_natDegree p
    have hrev_deg : p.reverse.natDegree = d - t := Polynomial.reverse_natDegree p
    have hrev_list : (List.range (d + 1)).reverse.map p.coeff =
        (List.range (p.reverse.natDegree + 1)).map p.reverse.coeff ++ List.replicate t 0 := by
      refine List.ext_getElem (by simp [hrev_deg]; omega) fun i hi₁ hi₂ ↦ ?_
      have hid : i < d + 1 := by simpa using hi₁
      rw [List.getElem_map, List.getElem_reverse, List.getElem_range]
      simp only [List.length_range]
      rw [show d + 1 - 1 - i = d - i by omega]
      by_cases hlt : i < p.reverse.natDegree + 1
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_map, List.getElem_range,
          Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
      · rw [List.getElem_append_right (by simpa using Nat.not_lt.mp hlt), List.getElem_replicate]
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rw [descartesSignVariations_def, descartesSignVariations_def]
    calc List.signVariations ((List.range (p.reverse.natDegree + 1)).map p.reverse.coeff)
        = List.signVariations ((List.range (p.reverse.natDegree + 1)).map p.reverse.coeff ++
            List.replicate t 0) := (signVariations_append_replicate_zero _ _).symm
      _ = List.signVariations ((List.range (d + 1)).reverse.map p.coeff) := by rw [← hrev_list]
      _ = List.signVariations ((List.range (d + 1)).map p.coeff) := by
          rw [List.map_reverse, List.signVariations_reverse]

private lemma list_signVariations_le_pred_length :
    ∀ l : List ℝ, List.signVariations l ≤ l.length - 1
  | [] => by simp
  | [_] => by simp
  | _ :: b :: t => by
    have ih := list_signVariations_le_pred_length (b :: t)
    rw [List.signVariations_cons]
    split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

/-- The number of sign variations of a polynomial is at most its degree. -/
theorem descartesSignVariations_le_natDegree (p : ℝ[X]) :
    descartesSignVariations p ≤ p.natDegree := by
  rw [descartesSignVariations_def]
  simpa using list_signVariations_le_pred_length ((List.range (p.natDegree + 1)).map p.coeff)

private lemma list_firstSign_ne_neg_one_of_nonneg :
    ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x) → List.firstSign l ≠ -1
  | [], _ => by simp
  | a :: t, h => by
    rcases eq_or_lt_of_le (h a (by simp)) with rfl | hpos
    · rw [List.firstSign_zero_cons]
      exact list_firstSign_ne_neg_one_of_nonneg fun x hx ↦ h x (by simp [hx])
    · rw [List.firstSign_cons_of_ne_zero t hpos.ne', sign_pos hpos]; decide

private lemma list_signVariations_eq_zero_of_nonneg :
    ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x) → List.signVariations l = 0
  | [], _ => by simp
  | a :: t, h => by
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ h x (by simp [hx])
    rw [List.signVariations_cons, list_signVariations_eq_zero_of_nonneg ht, add_zero]
    have hmul : SignType.sign a * List.firstSign t ≠ -1 := by
      rcases eq_or_lt_of_le (h a (by simp)) with rfl | hpos
      · simp
      · rw [sign_pos hpos, one_mul]; exact list_firstSign_ne_neg_one_of_nonneg ht
    simp [hmul]

/-- A polynomial with all nonnegative coefficients has zero sign variations. -/
theorem descartesSignVariations_eq_zero_of_nonneg {p : ℝ[X]} (h : ∀ k, 0 ≤ p.coeff k) :
    descartesSignVariations p = 0 := by
  rw [descartesSignVariations_def]
  refine list_signVariations_eq_zero_of_nonneg fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
  exact h k

private lemma signType_mul_eq_neg_one_iff {s t : SignType} (hs : s ≠ 0) (ht : t ≠ 0) :
    s * t = -1 ↔ s ≠ t := by
  cases s <;> cases t <;> simp_all

private lemma signType_ne_iff_eq_of_ne_zero {a b c : SignType}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) :
    b ≠ c ↔ a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma list_even_signVariations_iff :
    ∀ {l : List ℝ}, List.firstSign l ≠ 0 →
      (Even (List.signVariations l) ↔ List.firstSign l = List.lastSign l)
  | [], hl => absurd List.firstSign_nil hl
  | a :: t, hl => by
    by_cases ha : a = 0
    · subst ha
      rw [List.firstSign_zero_cons] at hl ⊢
      have hlt : List.lastSign t ≠ 0 := by
        rwa [ne_eq, List.lastSign_eq_zero_iff_firstSign_eq_zero]
      rw [List.signVariations_zero_cons, List.lastSign_cons,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      exact list_even_signVariations_iff hl
    · rw [List.firstSign_cons_of_ne_zero t ha]
      have hsa : SignType.sign a ≠ 0 := by simpa [sign_eq_zero_iff] using ha
      by_cases hft : List.firstSign t = 0
      · have hlt : List.lastSign t = 0 := List.lastSign_eq_zero_iff_firstSign_eq_zero.mpr hft
        have hall : ∀ x ∈ t, x = 0 := List.firstSign_eq_zero_iff.mp hft
        rw [List.lastSign_cons, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, List.signVariations_cons,
          hft, mul_zero, List.signVariations_eq_zero_of_forall_eq_zero hall]
        simp
      · have hlt : List.lastSign t ≠ 0 := by
          rwa [ne_eq, List.lastSign_eq_zero_iff_firstSign_eq_zero]
        rw [List.lastSign_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, List.signVariations_cons]
        have ih := list_even_signVariations_iff hft
        by_cases heq : SignType.sign a = List.firstSign t
        · have hmul : SignType.sign a * List.firstSign t ≠ -1 := by
            rw [ne_eq, signType_mul_eq_neg_one_iff hsa hft]; exact not_not.mpr heq
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmul, zero_add, heq]
          exact ih
        · have hmul : SignType.sign a * List.firstSign t = -1 :=
            (signType_mul_eq_neg_one_iff hsa hft).mpr heq
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmul h, add_comm 1 _, Nat.even_add_one, ih]
          exact signType_ne_iff_eq_of_ne_zero hsa hft hlt heq

private lemma sign_eq_sign_iff_mul_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    SignType.sign a = SignType.sign b ↔ 0 < a * b := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · rw [sign_neg ha', sign_neg hb']
    exact ⟨fun _ ↦ mul_pos_of_neg_of_neg ha' hb', fun _ ↦ rfl⟩
  · rw [sign_neg ha', sign_pos hb']
    exact ⟨fun h ↦ by contradiction,
      fun h ↦ absurd h (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg ha'.le hb'.le))⟩
  · rw [sign_pos ha', sign_neg hb']
    exact ⟨fun h ↦ by contradiction,
      fun h ↦ absurd h (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha'.le hb'.le))⟩
  · rw [sign_pos ha', sign_pos hb']
    exact ⟨fun _ ↦ mul_pos ha' hb', fun _ ↦ rfl⟩

/-- **Parity criterion for sign variations.** For a nonzero real polynomial $p \in \mathbb{R}[X]$
with $p(0) \neq 0$, the sign-variation count $V(p)$ is even if and only if the constant term
and leading coefficient have the same sign. -/
theorem even_descartesSignVariations_iff {p : ℝ[X]} (hp : p ≠ 0) (h0 : p.coeff 0 ≠ 0) :
    Even (descartesSignVariations p) ↔ 0 < p.coeff 0 * p.leadingCoeff := by
  set l : List ℝ := (List.range (p.natDegree + 1)).map p.coeff
  have hfirst : List.firstSign l = SignType.sign (p.coeff 0) := by
    change List.firstSign ((List.range (p.natDegree + 1)).map p.coeff) = _
    rw [List.range_succ_eq_map, List.map_cons, List.firstSign_cons_of_ne_zero _ h0]
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlast : List.lastSign l = SignType.sign p.leadingCoeff := by
    change List.lastSign ((List.range (p.natDegree + 1)).map p.coeff) = _
    rw [List.range_succ, List.map_append, List.map_singleton, List.lastSign_append,
      List.lastSign_singleton, Polynomial.coeff_natDegree]
    have hslc : SignType.sign p.leadingCoeff ≠ 0 := by simpa [sign_eq_zero_iff] using hlc
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hslc
  have hf_ne : List.firstSign l ≠ 0 := by rw [hfirst]; simpa [sign_eq_zero_iff] using h0
  rw [descartesSignVariations_def, list_even_signVariations_iff hf_ne, hfirst, hlast,
    sign_eq_sign_iff_mul_pos h0 hlc]

/-- **Linear-factor sign-variation increase.** Multiplying any nonzero real polynomial $q$ by
$X - r$ with $r > 0$ strictly increases the number of coefficient sign variations. -/
theorem descartesSignVariations_mul_X_sub_pos {q : ℝ[X]} (hq : q ≠ 0) {r : ℝ} (hr : 0 < r) :
    descartesSignVariations q + 1 ≤ descartesSignVariations ((X - C r) * q) := by
  rw [descartesSignVariations_eq_signVariations, descartesSignVariations_eq_signVariations]
  exact Polynomial.succ_signVariations_le_X_sub_C_mul hr hq

private lemma exists_factor_X_pow (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ (q : ℝ[X]) (m : ℕ), q ≠ 0 ∧ q.coeff 0 ≠ 0 ∧ p = q * X ^ m := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h0 : p.coeff 0 ≠ 0
    · exact ⟨p, 0, hp, h0, by simp⟩
    · push Not at h0
      have hdvd : X ∣ p := by
        rw [← sub_zero (X : ℝ[X]), ← map_zero C, Polynomial.dvd_iff_isRoot,
          Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, h0]
      rcases hdvd with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h ↦ hp (by simp [hr, h])
      have hrdeg : r.natDegree < d := by
        rw [← hn, hr, mul_comm, Polynomial.natDegree_mul_X hr0]; omega
      rcases ih r.natDegree hrdeg r hr0 rfl with ⟨q, m, hq, hq0, rfl⟩
      exact ⟨q, m + 1, hq, hq0, by rw [hr, pow_succ]; ring⟩

private lemma exists_eval_same_sign_leadingCoeff {q : ℝ[X]} (hq : q ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ 0 < q.leadingCoeff * q.eval R := by
  by_cases hd : q.natDegree = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp only [Polynomial.leadingCoeff_C, Polynomial.eval_C]
    exact mul_self_pos.mpr fun hc ↦ hq (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc,
      map_zero])
  · set d := q.natDegree
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    have hlc_abs : 0 < |q.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
    set S : ℝ := ∑ k ∈ Finset.range d, |q.coeff k|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    set R : ℝ := 2 + S / |q.leadingCoeff|
    have hR1 : 1 < R := by linarith [div_nonneg hS hlc_abs.le]
    have hR0 : 0 < R := by linarith
    refine ⟨R, hR0, ?_⟩
    set tail : ℝ := ∑ k ∈ Finset.range d, q.coeff k * R ^ k
    have heval : q.eval R = q.leadingCoeff * R ^ d + tail := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, add_comm]
    have hSR : S < |q.leadingCoeff| * R := by
      have : |q.leadingCoeff| * R = 2 * |q.leadingCoeff| + S := by
        dsimp [R]; rw [mul_add, mul_div_cancel₀ S hlc_abs.ne']; ring
      linarith
    have htail : |tail| < |q.leadingCoeff| * R ^ d := by
      calc |tail|
          ≤ ∑ k ∈ Finset.range d, |q.coeff k * R ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range d, |q.coeff k| * R ^ k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_pow, abs_of_pos hR0]
        _ ≤ ∑ k ∈ Finset.range d, |q.coeff k| * R ^ (d - 1) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hR1.le (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
        _ = S * R ^ (d - 1) := (Finset.sum_mul _ _ _).symm
        _ < (|q.leadingCoeff| * R) * R ^ (d - 1) := mul_lt_mul_of_pos_right hSR (pow_pos hR0 _)
        _ = |q.leadingCoeff| * R ^ d := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
    rw [heval, show q.leadingCoeff * (q.leadingCoeff * R ^ d + tail) =
      |q.leadingCoeff| ^ 2 * R ^ d + q.leadingCoeff * tail by rw [sq_abs]; ring]
    have hlt : |q.leadingCoeff * tail| < |q.leadingCoeff| ^ 2 * R ^ d := by
      rw [abs_mul, sq, mul_assoc]; exact mul_lt_mul_of_pos_left htail hlc_abs
    linarith [neg_abs_le (q.leadingCoeff * tail)]

private lemma even_descartesSignVariations_of_posRealRootCount_eq_zero {p : ℝ[X]} (hp : p ≠ 0)
    (h0 : posRealRootCount p = 0) : Even (descartesSignVariations p) := by
  rcases exists_factor_X_pow p hp with ⟨q, m, hq, hq0, rfl⟩
  rw [descartesSignVariations_mul_X_pow, even_descartesSignVariations_iff hq hq0]
  by_contra hle
  push Not at hle
  have hneg : q.coeff 0 * q.leadingCoeff < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero hq0 (Polynomial.leadingCoeff_ne_zero.mpr hq))
  rcases exists_eval_same_sign_leadingCoeff hq with ⟨R, hRpos, hRsign⟩
  have hq_no_pos : ∀ x : ℝ, 0 < x → q.eval x ≠ 0 := by
    intro x hx hqx
    have hmem : x ∈ (q * X ^ m).roots.filter (0 < ·) := by
      rw [Multiset.mem_filter, Polynomial.mem_roots hp]
      exact ⟨by simp [Polynomial.IsRoot, hqx], hx⟩
    have : 0 < posRealRootCount (q * X ^ m) :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨x, hmem⟩
    omega
  have hcont : ContinuousOn (fun x ↦ q.eval x) (Set.Icc 0 R) := q.continuous.continuousOn
  have he0 : q.eval 0 = q.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero q).symm
  have hzero_mem : ∃ x ∈ Set.Icc 0 R, q.eval x = 0 := by
    rcases lt_or_gt_of_ne hq0 with hq0_neg | hq0_pos
    · have : 0 < q.leadingCoeff := by nlinarith
      have : 0 < q.eval R := by nlinarith
      exact intermediate_value_Icc hRpos.le hcont ⟨by linarith, by linarith⟩
    · have : q.leadingCoeff < 0 := by nlinarith
      have : q.eval R < 0 := by nlinarith
      exact intermediate_value_Icc' hRpos.le hcont ⟨by linarith, by linarith⟩
  rcases hzero_mem with ⟨x, hxIcc, hxeval⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact hq0 (he0.symm.trans hxeval)
  exact hq_no_pos x (lt_of_le_of_ne hxIcc.1 hx0.symm) hxeval

private lemma even_descartesSignVariations_mul_X_sub_pos_iff {q : ℝ[X]} (hq : q ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Even (descartesSignVariations ((X - C r) * q)) ↔ ¬ Even (descartesSignVariations q) := by
  rcases exists_factor_X_pow q hq with ⟨q₀, m, hq₀, hq₀0, rfl⟩
  rw [show (X - C r) * (q₀ * X ^ m) = ((X - C r) * q₀) * X ^ m by ring,
    descartesSignVariations_mul_X_pow, descartesSignVariations_mul_X_pow]
  have hprod_ne : (X - C r) * q₀ ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hq₀
  have hprod_0 : ((X - C r) * q₀).coeff 0 = -r * q₀.coeff 0 := by simp [Polynomial.mul_coeff_zero]
  have hprod_0_ne : ((X - C r) * q₀).coeff 0 ≠ 0 := by
    rw [hprod_0]; exact mul_ne_zero (neg_ne_zero.mpr hr.ne') hq₀0
  have hprod_lc : ((X - C r) * q₀).leadingCoeff = q₀.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul]
  rw [even_descartesSignVariations_iff hprod_ne hprod_0_ne,
    even_descartesSignVariations_iff hq₀ hq₀0, hprod_0, hprod_lc]
  have hnz : q₀.coeff 0 * q₀.leadingCoeff ≠ 0 :=
    mul_ne_zero hq₀0 (Polynomial.leadingCoeff_ne_zero.mpr hq₀)
  constructor
  · intro h1 h2; linarith [show -r * q₀.coeff 0 * q₀.leadingCoeff < 0 by nlinarith]
  · intro h1; push Not at h1
    have : q₀.coeff 0 * q₀.leadingCoeff < 0 := lt_of_le_of_ne h1 hnz
    nlinarith

/-- **Descartes's Rule of Signs (upper bound and parity).** For any nonzero real polynomial
$p \in \mathbb{R}[X]$, the number of positive real roots counted with multiplicity satisfies
$r_+(p) \le V(p)$ and $V(p) - r_+(p)$ is even. -/
theorem descartes_posRealRoots_le_parity_signVariations {p : ℝ[X]} (hp : p ≠ 0) :
    posRealRootCount p ≤ descartesSignVariations p ∧
      Even (descartesSignVariations p - posRealRootCount p) := by
  have hle : posRealRootCount p ≤ descartesSignVariations p := by
    rw [posRealRootCount_def, ← Multiset.countP_eq_card_filter,
      descartesSignVariations_eq_signVariations]
    exact Polynomial.roots_countP_pos_le_signVariations p
  refine ⟨hle, ?_⟩
  suffices h : ∀ k : ℕ, ∀ f : ℝ[X], f ≠ 0 → posRealRootCount f = k →
      Even (descartesSignVariations f - k) from h (posRealRootCount p) p hp rfl
  intro k
  induction k with
  | zero =>
    intro f hf hk
    simpa using even_descartesSignVariations_of_posRealRootCount_eq_zero hf hk
  | succ m ih =>
    intro f hf hk
    have hpos : 0 < (f.roots.filter (0 < ·)).card := by
      rw [← posRealRootCount_def, hk]; exact Nat.succ_pos m
    rcases Multiset.card_pos_iff_exists_mem.mp hpos with ⟨r, hr_mem⟩
    rw [Multiset.mem_filter, Polynomial.mem_roots hf] at hr_mem
    rcases hr_mem with ⟨hroot, hr_pos⟩
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨q, rfl⟩
    have hq : q ≠ 0 := fun hq0 ↦ hf (by simp [hq0])
    have hcount : posRealRootCount ((X - C r) * q) = posRealRootCount q + 1 := by
      rw [posRealRootCount_def, posRealRootCount_def, Polynomial.roots_mul hf,
        Polynomial.roots_X_sub_C, Multiset.filter_add, Multiset.card_add]
      have hr_sing : ({r} : Multiset ℝ).filter (0 < ·) = {r} := by simp [hr_pos]
      rw [hr_sing, Multiset.card_singleton, add_comm]
    have hqm : posRealRootCount q = m := by omega
    have hq_le : m ≤ descartesSignVariations q := by
      rw [← hqm, posRealRootCount_def, ← Multiset.countP_eq_card_filter,
        descartesSignVariations_eq_signVariations]
      exact Polynomial.roots_countP_pos_le_signVariations q
    have hstep : descartesSignVariations q + 1 ≤ descartesSignVariations ((X - C r) * q) :=
      descartesSignVariations_mul_X_sub_pos hq hr_pos
    have hq_even : Even (descartesSignVariations q - m) := ih q hq hqm
    have hpar := even_descartesSignVariations_mul_X_sub_pos_iff hq hr_pos
    rw [Nat.even_sub (by omega)] at hq_even ⊢
    rw [Nat.even_add_one]
    tauto

/-- If $p \neq 0$ has zero sign variations, then $p$ has no positive real roots. -/
theorem posRealRootCount_eq_zero_of_signVariations_eq_zero {p : ℝ[X]} (hp : p ≠ 0)
    (hv : descartesSignVariations p = 0) : posRealRootCount p = 0 := by
  have := (descartes_posRealRoots_le_parity_signVariations hp).1; omega

/-- If $p \neq 0$ has exactly one sign variation, then $p$ has a unique positive real root,
and it is simple (multiplicity $1$). -/
theorem posRealRootCount_eq_one_of_signVariations_eq_one {p : ℝ[X]} (hp : p ≠ 0)
    (hv : descartesSignVariations p = 1) : posRealRootCount p = 1 := by
  rcases descartes_posRealRoots_le_parity_signVariations hp with ⟨hle, heven⟩
  rw [hv] at hle heven
  have hne : posRealRootCount p ≠ 0 := fun h0 ↦ by simp [h0] at heven
  omega

private lemma comp_neg_X_invol (p : ℝ[X]) : (p.comp (-X)).comp (-X) = p := by
  rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]

private lemma comp_neg_X_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : p.comp (-X) ≠ 0 := fun h0 ↦
  hp (by rw [← comp_neg_X_invol p, h0, Polynomial.zero_comp])

/-- The negative real root count of $p$ equals the positive real root count of $p(-X)$. -/
theorem negRealRootCount_eq_posRealRootCount_comp_neg_X {p : ℝ[X]} (hp : p ≠ 0) :
    negRealRootCount p = posRealRootCount (p.comp (-X)) := by
  have hle_mult : ∀ f : ℝ[X], f ≠ 0 → ∀ x : ℝ,
      f.rootMultiplicity (-x) ≤ (f.comp (-X)).rootMultiplicity x := by
    intro f hf x
    rw [Polynomial.le_rootMultiplicity_iff (comp_neg_X_ne_zero hf)]
    rcases Polynomial.pow_rootMultiplicity_dvd f (-x) with ⟨g, hg⟩
    refine ⟨((-1 : ℝ[X]) ^ f.rootMultiplicity (-x)) * g.comp (-X), ?_⟩
    have hlin : (X - C (-x)).comp (-X) = -(X - C x) := by
      simp [Polynomial.X_comp, Polynomial.C_comp]; ring
    calc f.comp (-X)
        = ((X - C (-x)) ^ f.rootMultiplicity (-x) * g).comp (-X) := by rw [← hg]
      _ = (-(X - C x)) ^ f.rootMultiplicity (-x) * g.comp (-X) := by
          rw [Polynomial.mul_comp, Polynomial.pow_comp, hlin]
      _ = (X - C x) ^ f.rootMultiplicity (-x) *
          ((-1 : ℝ[X]) ^ f.rootMultiplicity (-x) * g.comp (-X)) := by
          rw [neg_eq_neg_one_mul, mul_pow]; ring
  have hmult : ∀ r : ℝ, (p.comp (-X)).rootMultiplicity r = p.rootMultiplicity (-r) := fun r ↦
    le_antisymm
      (by simpa [comp_neg_X_invol] using hle_mult (p.comp (-X)) (comp_neg_X_ne_zero hp) (-r))
      (hle_mult p hp r)
  rw [negRealRootCount_def, posRealRootCount_def]
  have hmap : (p.roots.filter (· < 0)).map (fun x ↦ -x) = (p.comp (-X)).roots.filter (0 < ·) := by
    ext r
    rw [Multiset.count_filter, Multiset.count_map]
    by_cases hr : 0 < r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, Multiset.filter_filter]
      have hfilt : p.roots.filter (fun a ↦ r = -a ∧ a < 0) = p.roots.filter (-r = ·) :=
        Multiset.filter_congr fun a _ ↦
          ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
      rw [hfilt, ← Multiset.count_eq_card_filter_eq, Polynomial.count_roots,
        Polynomial.count_roots, hmult]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro x hx heq; rw [Multiset.mem_filter] at hx; linarith
  rw [← Multiset.card_map (fun x : ℝ ↦ -x), hmap]

/-- **Descartes's Rule of Signs for negative roots.** For any nonzero real polynomial $p$,
$r_-(p) \le V(p(-X))$ and $V(p(-X)) - r_-(p)$ is even. -/
theorem descartes_negRealRoots_le_parity_signVariations {p : ℝ[X]} (hp : p ≠ 0) :
    negRealRootCount p ≤ descartesSignVariations (p.comp (-X)) ∧
      Even (descartesSignVariations (p.comp (-X)) - negRealRootCount p) := by
  rw [negRealRootCount_eq_posRealRootCount_comp_neg_X hp]
  exact descartes_posRealRoots_le_parity_signVariations (comp_neg_X_ne_zero hp)

/-! ### Part II: Vincent–Collins–Akritas (VCA) Möbius Interval Transformation -/

/-- Homogenized degree-$n$ VCA Möbius transformation of a polynomial on $(a, b)$. -/
private noncomputable def homogMobius (n : ℕ) (a b : ℝ) (f : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (f.coeff k) * (C a + C b * X) ^ k * (1 + X) ^ (n - k)

/-- **Vincent–Collins–Akritas (VCA) Möbius polynomial** on the interval $(a, b)$:
$M_{a,b}(p)(t) = \sum_{k=0}^{d} a_k (a + b t)^k (1 + t)^{d - k}$ where $d = \deg^+ p$. -/
noncomputable def vcaMobiusPoly (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    C (p.coeff k) * (C a + C b * X) ^ k * (1 + X) ^ (p.natDegree - k)

/-- Definitional unfolding of `vcaMobiusPoly`. -/
theorem vcaMobiusPoly_def (a b : ℝ) (p : ℝ[X]) :
    vcaMobiusPoly a b p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        C (p.coeff k) * (C a + C b * X) ^ k * (1 + X) ^ (p.natDegree - k) := by rfl

private lemma homogMobius_eval {n : ℕ} {a b : ℝ} {f : ℝ[X]} (hf : f.natDegree ≤ n)
    {t : ℝ} (ht : t ≠ -1) :
    (homogMobius n a b f).eval t = (1 + t) ^ n * f.eval ((a + b * t) / (1 + t)) := by
  have h1t : 1 + t ≠ 0 := fun h ↦ ht (by linarith)
  rw [homogMobius, show Polynomial.eval t _ = (Polynomial.evalRingHom t) _ from rfl,
    map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change (C (f.coeff k) * (C a + C b * X) ^ k * (1 + X) ^ (n - k)).eval t = _
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X, div_pow]
  rw [show (1 + t) ^ n = (1 + t) ^ k * (1 + t) ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
  have h1tk : (1 + t) ^ k ≠ 0 := pow_ne_zero k h1t
  field_simp [h1tk]

/-- Exact evaluation identity for the VCA Möbius transformation at any $t \neq -1$. -/
theorem vcaMobiusPoly_eval (a b : ℝ) (p : ℝ[X]) {t : ℝ} (ht : t ≠ -1) :
    (vcaMobiusPoly a b p).eval t =
      (1 + t) ^ p.natDegree * p.eval ((a + b * t) / (1 + t)) :=
  homogMobius_eval le_rfl ht

private lemma homogMobius_mul {m n : ℕ} {a b : ℝ} {f g : ℝ[X]}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    homogMobius (m + n) a b (f * g) = homogMobius m a b f * homogMobius n a b g := by
  have hfg : (f * g).natDegree ≤ m + n :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hf hg)
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (-1 : ℝ))).mono fun t ht ↦ ?_
  have ht1 : t ≠ -1 := by simpa using ht.2
  change (homogMobius (m + n) a b (f * g)).eval t =
    (homogMobius m a b f * homogMobius n a b g).eval t
  rw [homogMobius_eval hfg ht1, Polynomial.eval_mul, Polynomial.eval_mul,
    homogMobius_eval hf ht1, homogMobius_eval hg ht1, pow_add]
  ring

private lemma homogMobius_pow {n : ℕ} {a b : ℝ} {f : ℝ[X]} (hf : f.natDegree ≤ 1) :
    homogMobius n a b (f ^ n) = (homogMobius 1 a b f) ^ n := by
  induction n with
  | zero => simp [homogMobius]
  | succ k ih =>
    have hfk : (f ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left k hf)
    rw [pow_succ, pow_succ, homogMobius_mul hfk hf, ih]

private lemma homogMobius_one_X_sub_C {a b x : ℝ} (hbx : b - x ≠ 0) :
    homogMobius 1 a b (X - C x) = C (b - x) * (X - C ((x - a) / (b - x))) := by
  rw [homogMobius, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, mul_one,
    Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
    Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero one_ne_zero, sub_zero, map_one, one_mul]
  rw [mul_sub, ← map_mul C, mul_div_cancel₀ _ hbx, map_sub C b x, map_sub C x a, map_neg C x]
  ring

private lemma mobius_pos_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    0 < (x - a) / (b - x) :=
  div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)

private lemma mobius_left_inv {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    (a + b * ((x - a) / (b - x))) / (1 + (x - a) / (b - x)) = x := by
  have hbx : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hba : b - a ≠ 0 := (sub_pos.mpr (hx.1.trans hx.2)).ne'
  have hden : 1 + (x - a) / (b - x) ≠ 0 := by linarith [mobius_pos_of_mem_Ioo hx]
  field_simp [hbx, hden, hba]; ring

private lemma mobius_mem_Ioo_of_pos {a b t : ℝ} (hab : a < b) (ht : 0 < t) :
    (a + b * t) / (1 + t) ∈ Set.Ioo a b := by
  have h1t : 0 < 1 + t := by linarith
  exact ⟨(lt_div_iff₀ h1t).mpr (by nlinarith), (div_lt_iff₀ h1t).mpr (by nlinarith)⟩

private lemma mobius_right_inv {a b t : ℝ} (hab : a < b) (ht : 0 < t) :
    ((a + b * t) / (1 + t) - a) / (b - (a + b * t) / (1 + t)) = t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have hden : b - (a + b * t) / (1 + t) ≠ 0 :=
    (sub_pos.mpr (mobius_mem_Ioo_of_pos hab ht).2).ne'
  rw [div_eq_iff hden]
  field_simp [h1t]; ring

/-- The VCA Möbius polynomial of a nonzero polynomial on a nonempty open interval $(a, b)$ is
nonzero. -/
theorem vcaMobiusPoly_ne_zero {a b : ℝ} {p : ℝ[X]} (hp : p ≠ 0) (hab : a < b) :
    vcaMobiusPoly a b p ≠ 0 := by
  intro hzero
  have hvanish : ∀ x ∈ Set.Ioo a b, p.eval x = 0 := by
    intro x hx
    set t := (x - a) / (b - x)
    have ht_pos : 0 < t := mobius_pos_of_mem_Ioo hx
    have hev := vcaMobiusPoly_eval a b p (by linarith : t ≠ -1)
    rw [hzero, Polynomial.eval_zero, mobius_left_inv hx] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ (by linarith))
  have hsub : Set.Ioo a b ⊆ (p.roots.toFinset : Set ℝ) := fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hvanish x hx
  exact (Set.Ioo_infinite hab) ((p.roots.toFinset.finite_toSet).subset hsub)

private lemma rootMultiplicity_le_vcaMobiusPoly {a b x : ℝ} {p : ℝ[X]}
    (hp : p ≠ 0) (hab : a < b) (hx : x ∈ Set.Ioo a b) :
    p.rootMultiplicity x ≤ (vcaMobiusPoly a b p).rootMultiplicity ((x - a) / (b - x)) := by
  rw [Polynomial.le_rootMultiplicity_iff (vcaMobiusPoly_ne_zero hp hab)]
  set m := p.rootMultiplicity x
  rcases Polynomial.pow_rootMultiplicity_dvd p x with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := fun hr0 ↦ hp (by rw [hr, hr0, mul_zero])
  have hpow_ne : (X - C x) ^ m ≠ 0 := pow_ne_zero m (Polynomial.X_sub_C_ne_zero x)
  have hdeg : p.natDegree = m + r.natDegree := by
    rw [hr, Polynomial.natDegree_mul hpow_ne hr_ne,
      (Polynomial.monic_X_sub_C x).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hpow_deg : ((X - C x) ^ m).natDegree ≤ m := by
    rw [(Polynomial.monic_X_sub_C x).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hlin_deg : (X - C x).natDegree ≤ 1 := (Polynomial.natDegree_X_sub_C x).le
  have hfactor : vcaMobiusPoly a b p =
      (homogMobius 1 a b (X - C x)) ^ m * homogMobius r.natDegree a b r := by
    change homogMobius p.natDegree a b p = _
    rw [hdeg, hr, homogMobius_mul hpow_deg le_rfl, homogMobius_pow hlin_deg]
  rw [homogMobius_one_X_sub_C (sub_pos.mpr hx.2).ne', mul_pow] at hfactor
  exact ⟨C (b - x) ^ m * homogMobius r.natDegree a b r, by rw [hfactor]; ring⟩

/-- **VCA zero-variation exclusion certificate.** If $V(M_{a,b}(p)) = 0$ for $p \neq 0$ and
$a < b$, then $p$ has no root in the open interval $(a, b)$. -/
theorem no_root_Ioo_of_vcaMobiusPoly_signVariations_eq_zero {a b : ℝ} {p : ℝ[X]}
    (hp : p ≠ 0) (hab : a < b) (hv : descartesSignVariations (vcaMobiusPoly a b p) = 0) :
    ∀ x ∈ Set.Ioo a b, ¬ p.IsRoot x := by
  intro x hx hroot
  have hq : vcaMobiusPoly a b p ≠ 0 := vcaMobiusPoly_ne_zero hp hab
  have hcount : posRealRootCount (vcaMobiusPoly a b p) = 0 :=
    posRealRootCount_eq_zero_of_signVariations_eq_zero hq hv
  set t := (x - a) / (b - x)
  have ht_pos : 0 < t := mobius_pos_of_mem_Ioo hx
  have hqroot : (vcaMobiusPoly a b p).IsRoot t := by
    rw [Polynomial.IsRoot, vcaMobiusPoly_eval a b p (by linarith : t ≠ -1),
      mobius_left_inv hx, hroot.eq_zero, mul_zero]
  have hmem : t ∈ (vcaMobiusPoly a b p).roots.filter (0 < ·) := by
    rw [Multiset.mem_filter, Polynomial.mem_roots hq]; exact ⟨hqroot, ht_pos⟩
  have : 0 < posRealRootCount (vcaMobiusPoly a b p) :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨t, hmem⟩
  omega

/-- **VCA one-variation simple-root isolation certificate.** If $V(M_{a,b}(p)) = 1$ for $p \neq 0$
and $a < b$, then $p$ has a unique root $x_0 \in (a, b)$, and $x_0$ is a simple root
(`p.rootMultiplicity x_0 = 1`). -/
theorem existsUnique_simple_root_Ioo_of_vcaMobiusPoly_signVariations_eq_one {a b : ℝ} {p : ℝ[X]}
    (hp : p ≠ 0) (hab : a < b) (hv : descartesSignVariations (vcaMobiusPoly a b p) = 1) :
    (∃! x, x ∈ Set.Ioo a b ∧ p.IsRoot x) ∧
      ∀ x ∈ Set.Ioo a b, p.IsRoot x → p.rootMultiplicity x = 1 := by
  set q := vcaMobiusPoly a b p
  have hq : q ≠ 0 := vcaMobiusPoly_ne_zero hp hab
  have hcard : (q.roots.filter (0 < ·)).card = 1 :=
    posRealRootCount_eq_one_of_signVariations_eq_one hq hv
  rcases Multiset.card_eq_one.mp hcard with ⟨t₀, ht₀_eq⟩
  have ht₀_mem : t₀ ∈ q.roots.filter (0 < ·) := by rw [ht₀_eq]; simp
  rw [Multiset.mem_filter, Polynomial.mem_roots hq] at ht₀_mem
  rcases ht₀_mem with ⟨ht₀_root, ht₀_pos⟩
  have huniq_t : ∀ t : ℝ, 0 < t → q.IsRoot t → t = t₀ := fun t ht_pos ht_root ↦ by
    have hmem : t ∈ q.roots.filter (0 < ·) := by
      rw [Multiset.mem_filter, Polynomial.mem_roots hq]; exact ⟨ht_root, ht_pos⟩
    rwa [ht₀_eq, Multiset.mem_singleton] at hmem
  have hq_mult : q.rootMultiplicity t₀ = 1 := by
    have hct : Multiset.count t₀ (q.roots.filter (0 < ·)) = 1 := by rw [ht₀_eq]; simp
    rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ absurd ht₀_pos h,
      Polynomial.count_roots] at hct
    exact hct
  set x₀ := (a + b * t₀) / (1 + t₀)
  have hx₀_root : p.IsRoot x₀ := by
    have hev := vcaMobiusPoly_eval a b p (by linarith : t₀ ≠ -1)
    rw [show vcaMobiusPoly a b p = q from rfl, ht₀_root.eq_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ (by linarith))
  have hx_uniq : ∀ x : ℝ, x ∈ Set.Ioo a b → p.IsRoot x → x = x₀ := fun x hx hroot ↦ by
    set t := (x - a) / (b - x)
    have ht_pos : 0 < t := mobius_pos_of_mem_Ioo hx
    have hqroot : q.IsRoot t := by
      rw [Polynomial.IsRoot, show q = vcaMobiusPoly a b p from rfl,
        vcaMobiusPoly_eval a b p (by linarith : t ≠ -1), mobius_left_inv hx,
        hroot.eq_zero, mul_zero]
    have htt₀ : t = t₀ := huniq_t t ht_pos hqroot
    calc x = (a + b * t) / (1 + t) := (mobius_left_inv hx).symm
      _ = x₀ := by rw [htt₀]
  refine ⟨⟨x₀, ⟨mobius_mem_Ioo_of_pos hab ht₀_pos, hx₀_root⟩,
    fun x ⟨hx, hroot⟩ ↦ hx_uniq x hx hroot⟩, ?_⟩
  intro x hx hroot
  have hge : 1 ≤ p.rootMultiplicity x :=
    Nat.one_le_iff_ne_zero.mpr (by rw [← pos_iff_ne_zero,
      Polynomial.rootMultiplicity_pos hp]; exact hroot)
  have hle : p.rootMultiplicity x ≤ 1 := by
    have h1 := rootMultiplicity_le_vcaMobiusPoly hp hab hx
    have htx : (x - a) / (b - x) = t₀ := by
      rw [hx_uniq x hx hroot, mobius_right_inv hab ht₀_pos]
    rwa [htx, show vcaMobiusPoly a b p = q from rfl, hq_mult] at h1
  omega

/-! ### Part III: Cauchy's and Fujiwara's Root-Modulus Upper Bounds -/

section CauchyFujiwara

variable {K : Type*} [NormedField K]

/-- **Cauchy's root-modulus upper bound** over any normed field $K$: $0$ when $\deg^+ p = 0$, and
$1 + \max_{0 \le k < \deg^+ p} \|a_k\| / \|a_n\|$ when $\deg^+ p \ge 1$. -/
noncomputable def cauchyRootBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    1 + (((Finset.range p.natDegree).sup fun k ↦
      ‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊ : NNReal) : ℝ)

/-- Definitional unfolding of `cauchyRootBound`. -/
theorem cauchyRootBound_def (p : K[X]) :
    cauchyRootBound p = if p.natDegree = 0 then 0 else
      1 + (((Finset.range p.natDegree).sup fun k ↦
        ‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊ : NNReal) : ℝ) := by rfl

/-- The Cauchy root bound of the zero polynomial is `0`. -/
@[simp, grind =]
theorem cauchyRootBound_zero : cauchyRootBound (0 : K[X]) = 0 := by simp [cauchyRootBound_def]

/-- The Cauchy root bound of a constant polynomial `C a` is `0`. -/
@[simp, grind =]
theorem cauchyRootBound_C (a : K) : cauchyRootBound (C a) = 0 := by simp [cauchyRootBound_def]

/-- The Cauchy root bound of the unit polynomial `1` is `0`. -/
@[simp, grind =]
theorem cauchyRootBound_one : cauchyRootBound (1 : K[X]) = 0 := cauchyRootBound_C 1

/-- The Cauchy root bound is always nonnegative. -/
@[simp]
theorem cauchyRootBound_nonneg (p : K[X]) : 0 ≤ cauchyRootBound p := by
  rw [cauchyRootBound_def]; split_ifs <;> positivity

/-- The Cauchy root bound of `X - C a` is `1 + ‖a‖`. -/
@[simp, grind =]
theorem cauchyRootBound_X_sub_C (a : K) : cauchyRootBound (X - C a) = 1 + ‖a‖ := by
  have hdeg : (X - C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  rw [cauchyRootBound_def, ite_eq_right_iff.mpr (by omega), hdeg,
    (Polynomial.monic_X_sub_C a).leadingCoeff]
  simp [Finset.range_one]

/-- The Cauchy root bound of `X` is `1`. -/
@[simp, grind =]
theorem cauchyRootBound_X : cauchyRootBound (X : K[X]) = 1 := by
  simpa using cauchyRootBound_X_sub_C (0 : K)

/-- **Cauchy's root-modulus upper bound theorem.** Every root $z \in K$ of a nonzero polynomial
$p \in K[X]$ over a normed field satisfies $\|z\| \le B_{\mathrm{Cauchy}}(p)$. -/
theorem norm_le_cauchyRootBound {p : K[X]} (hp : p ≠ 0) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ cauchyRootBound p := by
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hn
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp hz
    exact absurd (Polynomial.C_eq_zero.mpr (by simpa using hz.eq_zero)) hp
  · set n := p.natDegree
    set M : ℝ := (((Finset.range n).sup fun k ↦ ‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊ : NNReal) : ℝ)
    rw [cauchyRootBound_def, ite_eq_right_iff.mpr (by omega)]
    by_cases hz1 : ‖z‖ ≤ 1
    · linarith [NNReal.coe_nonneg ((Finset.range n).sup fun k ↦ ‖p.coeff k‖₊ / ‖p.leadingCoeff‖₊)]
    · push Not at hz1
      have hz0 : 0 < ‖z‖ := by linarith
      have hlc_pos : 0 < ‖p.leadingCoeff‖ :=
        norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
      have heval : p.leadingCoeff * z ^ n = -∑ k ∈ Finset.range n, p.coeff k * z ^ k := by
        have h := hz.eq_zero
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree] at h
        exact eq_neg_of_add_eq_zero_right h
      have hcoeff_le : ∀ k ∈ Finset.range n, ‖p.coeff k‖ ≤ M * ‖p.leadingCoeff‖ := fun k hk ↦ by
        have hsup := Finset.le_sup (f := fun j ↦ ‖p.coeff j‖₊ / ‖p.leadingCoeff‖₊) hk
        have hdiv : ‖p.coeff k‖ / ‖p.leadingCoeff‖ ≤ M := by exact_mod_cast hsup
        exact (div_le_iff₀ hlc_pos).mp hdiv
      have hnorm : ‖p.leadingCoeff‖ * ‖z‖ ^ n ≤
          (M * ‖p.leadingCoeff‖) * ∑ k ∈ Finset.range n, ‖z‖ ^ k := by
        calc ‖p.leadingCoeff‖ * ‖z‖ ^ n
            = ‖-∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := by rw [← norm_pow, ← norm_mul, heval]
          _ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := by rw [norm_neg]; exact norm_sum_le _ _
          _ = ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ k :=
              Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_pow]
          _ ≤ ∑ k ∈ Finset.range n, (M * ‖p.leadingCoeff‖) * ‖z‖ ^ k :=
              Finset.sum_le_sum fun k hk ↦
                mul_le_mul_of_nonneg_right (hcoeff_le k hk) (pow_nonneg hz0.le k)
          _ = (M * ‖p.leadingCoeff‖) * ∑ k ∈ Finset.range n, ‖z‖ ^ k := (Finset.mul_sum _ _ _).symm
      have hmul : (‖z‖ - 1) * (‖p.leadingCoeff‖ * ‖z‖ ^ n) ≤
          (M * ‖p.leadingCoeff‖) * (‖z‖ ^ n - 1) := by
        calc (‖z‖ - 1) * (‖p.leadingCoeff‖ * ‖z‖ ^ n)
            ≤ (‖z‖ - 1) * ((M * ‖p.leadingCoeff‖) * ∑ k ∈ Finset.range n, ‖z‖ ^ k) :=
              mul_le_mul_of_nonneg_left hnorm (by linarith)
          _ = (M * ‖p.leadingCoeff‖) * ((∑ k ∈ Finset.range n, ‖z‖ ^ k) * (‖z‖ - 1)) := by ring
          _ = (M * ‖p.leadingCoeff‖) * (‖z‖ ^ n - 1) := by rw [geom_sum_mul]
      have hle_M : (‖z‖ - 1) * (‖p.leadingCoeff‖ * ‖z‖ ^ n) ≤ M * (‖p.leadingCoeff‖ * ‖z‖ ^ n) := by
        have hM0 : 0 ≤ M := NNReal.coe_nonneg _
        linarith [mul_le_mul_of_nonneg_left (show ‖z‖ ^ n - 1 ≤ ‖z‖ ^ n by linarith)
          (mul_nonneg hM0 hlc_pos.le)]
      linarith [le_of_mul_le_mul_right hle_M (mul_pos hlc_pos (pow_pos hz0 n))]

/-- **Combined Cauchy–Fujiwara root-modulus upper bound.** Every root $z \in K$ of a nonzero
polynomial $p \in K[X]$ over a normed field satisfies
$\|z\| \le \min(B_{\mathrm{Cauchy}}(p), B_{\mathrm{Fuj}}(p))$. -/
theorem cauchyFujiwara_rootModulus_upperBound {p : K[X]} (hp : p ≠ 0) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ min (cauchyRootBound p) p.fujiwaraBound :=
  le_min (norm_le_cauchyRootBound hp hz) (hz.norm_le_fujiwaraBound hp)

end CauchyFujiwara

/-! ### Part IV: Hadamard's Inequality and Mahler's Root-Separation Lower Bound -/

/-- **Polynomial discriminant** in terms of the leading coefficient $a \in \mathbb{C}$ and root
tuple $\alpha : \mathrm{Fin}\, d \to \mathbb{C}$:
$\mathrm{Disc}(a, \alpha) = a^{2 d - 2} \bigl(\prod_{i < j} (\alpha_j - \alpha_i)\bigr)^2$. -/
noncomputable def polyDiscriminant {d : ℕ} (a : ℂ) (α : Fin d → ℂ) : ℂ :=
  a ^ (2 * d - 2) * (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j - α i)) ^ 2

/-- Definitional unfolding of `polyDiscriminant`. -/
theorem polyDiscriminant_def {d : ℕ} (a : ℂ) (α : Fin d → ℂ) :
    polyDiscriminant a α =
      a ^ (2 * d - 2) * (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α j - α i)) ^ 2 := by rfl

/-- The polynomial discriminant equals $a^{2 d - 2} (\det V(\alpha))^2$, where $V(\alpha)$ is the
Vandermonde matrix of the roots. -/
theorem polyDiscriminant_eq_vandermonde_det_sq {d : ℕ} (a : ℂ) (α : Fin d → ℂ) :
    polyDiscriminant a α = a ^ (2 * d - 2) * (Matrix.vandermonde α).det ^ 2 := by
  rw [polyDiscriminant_def, Matrix.det_vandermonde]

/-- **Hadamard's determinant inequality** for complex square matrices:
$|\det A|^2 \le \prod_i \sum_j |A_{ij}|^2$. -/
theorem hadamard_det_sq_le_prod_sum_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
  calc
    ‖A.det‖ ^ 2 ≤ (∏ i : Fin d, ‖WithLp.toLp 2 (A i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_det_le_prod_norm_toLp A) 2
    _ = ∏ i : Fin d, ‖WithLp.toLp 2 (A i)‖ ^ 2 := (Finset.prod_pow _ _ _).symm
    _ = ∏ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 :=
      Finset.prod_congr rfl fun i _ ↦ EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A i))

private lemma sum_sq_range_le_cube_div_three (d : ℕ) :
    ∑ k ∈ Finset.range d, (k : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 / 3 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma mahlerMeasure_eq_of_factorization {d : ℕ} {p : ℂ[X]} (α : Fin d → ℂ)
    (hfac : p = C p.leadingCoeff * ∏ i : Fin d, (X - C (α i))) :
    p.mahlerMeasure = ‖p.leadingCoeff‖ * ∏ i : Fin d, max 1 ‖α i‖ := by
  conv_lhs => rw [hfac]
  rw [Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_const]
  congr 1
  have hprod : ∀ s : Finset (Fin d),
      (∏ i ∈ s, (X - C (α i))).mahlerMeasure = ∏ i ∈ s, max 1 ‖α i‖ := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [Polynomial.mahlerMeasure_one]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Polynomial.mahlerMeasure_mul,
        Polynomial.mahlerMeasure_X_sub_C, ih]
  exact hprod Finset.univ

private lemma mignotteMahler_aux {d : ℕ} (hd : 2 ≤ d)
    {p : ℂ[X]} (hp : p ≠ 0) (α : Fin d → ℂ)
    (hfac : p = C p.leadingCoeff * ∏ i : Fin d, (X - C (α i)))
    {i j : Fin d} (hij : i ≠ j) (hle_norm : ‖α i‖ ≤ ‖α j‖) :
    Real.sqrt 3 * (d : ℝ) ^ (-(((d : ℝ) + 2) / 2)) *
      (Real.sqrt ‖polyDiscriminant p.leadingCoeff α‖ / p.mahlerMeasure ^ (d - 1)) ≤
      ‖α j - α i‖ := by
  -- Step 1: Subtract row `i` from row `j` in `V(α)` and factor out `α j - α i`.
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.vandermonde α
  let W : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun m k ↦
      if m = j then ∑ r ∈ Finset.range (k : ℕ), α j ^ r * α i ^ ((k : ℕ) - 1 - r)
      else α m ^ (k : ℕ)
  have hdet_eq : V.det = (α j - α i) * W.det := by
    let V' : Matrix (Fin d) (Fin d) ℂ := V.updateRow j (V j - V i)
    have hV'det : V'.det = V.det := by
      have hzero : (V.updateRow j (V i)).det = 0 :=
        Matrix.det_zero_of_row_eq hij.symm (by simp [Matrix.updateRow_ne hij])
      dsimp [V']
      rw [sub_eq_add_neg, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
        ← neg_one_smul ℂ (V i), Matrix.det_updateRow_smul, hzero, mul_zero, add_zero]
    have hV'_eq : V' = W.updateRow j ((α j - α i) • W j) := by
      ext m k
      by_cases hmj : m = j
      · rw [hmj]
        simp only [V', W, Matrix.updateRow_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.of_apply, ↓reduceIte, V, Matrix.vandermonde_apply]
        exact ((Commute.all (α j) (α i)).mul_geom_sum₂ (k : ℕ)).symm
      · simp only [V', W, V, Matrix.updateRow_ne hmj, Matrix.of_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmj), Matrix.vandermonde_apply]
    rw [← hV'det, hV'_eq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  -- Step 2: Bound the squared Euclidean norm of each row `m ≠ j` and of row `j` of `W`.
  let M : Fin d → ℝ := fun m ↦ max 1 ‖α m‖
  have hM1 : ∀ m, 1 ≤ M m := fun m ↦ le_max_left 1 ‖α m‖
  have hM0 : ∀ m, 0 ≤ M m := fun m ↦ zero_le_one.trans (hM1 m)
  have hrow_ne : ∀ m : Fin d, m ≠ j →
      ∑ k : Fin d, ‖W m k‖ ^ 2 ≤ (d : ℝ) * (M m) ^ (2 * (d - 1)) := fun m hm ↦ by
    calc ∑ k : Fin d, ‖W m k‖ ^ 2
        ≤ ∑ _k : Fin d, (M m) ^ (2 * (d - 1)) := Finset.sum_le_sum fun k _ ↦ by
          rw [show W m k = α m ^ (k : ℕ) by simp [W, hm], norm_pow, ← pow_mul, mul_comm (k : ℕ) 2]
          exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖α m‖) _).trans
            (pow_le_pow_right₀ (hM1 m) (by have := k.isLt; omega))
      _ = (d : ℝ) * (M m) ^ (2 * (d - 1)) := by simp
  have hrow_j : ∑ k : Fin d, ‖W j k‖ ^ 2 ≤ ((d : ℝ) ^ 3 / 3) * (M j) ^ (2 * (d - 1)) := by
    have hterm : ∀ k : Fin d, ‖W j k‖ ≤ (k : ℝ) * (M j) ^ (d - 1) := fun k ↦ by
      rw [show W j k = ∑ r ∈ Finset.range (k : ℕ), α j ^ r * α i ^ ((k : ℕ) - 1 - r) by simp [W]]
      calc ‖∑ r ∈ Finset.range (k : ℕ), α j ^ r * α i ^ ((k : ℕ) - 1 - r)‖
          ≤ ∑ r ∈ Finset.range (k : ℕ), ‖α j ^ r * α i ^ ((k : ℕ) - 1 - r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range (k : ℕ), (M j) ^ (d - 1) := Finset.sum_le_sum fun r hr ↦ by
            have hrk : r < (k : ℕ) := Finset.mem_range.mp hr
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖α j‖ ^ r * ‖α i‖ ^ ((k : ℕ) - 1 - r)
                ≤ (M j) ^ r * (M j) ^ ((k : ℕ) - 1 - r) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖α j‖) r)
                    (pow_le_pow_left₀ (norm_nonneg _) (hle_norm.trans (le_max_right 1 ‖α j‖)) _)
                    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (hM0 j) _)
              _ = (M j) ^ (r + ((k : ℕ) - 1 - r)) := (pow_add _ _ _).symm
              _ ≤ (M j) ^ (d - 1) := pow_le_pow_right₀ (hM1 j) (by have := k.isLt; omega)
        _ = (k : ℝ) * (M j) ^ (d - 1) := by simp
    calc ∑ k : Fin d, ‖W j k‖ ^ 2
        ≤ ∑ k : Fin d, ((k : ℝ) * (M j) ^ (d - 1)) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hterm k) 2
      _ = (∑ k : Fin d, (k : ℝ) ^ 2) * (M j) ^ (2 * (d - 1)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2]
      _ = (∑ k ∈ Finset.range d, (k : ℝ) ^ 2) * (M j) ^ (2 * (d - 1)) := by
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2) d]
      _ ≤ ((d : ℝ) ^ 3 / 3) * (M j) ^ (2 * (d - 1)) :=
          mul_le_mul_of_nonneg_right (sum_sq_range_le_cube_div_three d) (pow_nonneg (hM0 j) _)
  -- Step 3: Apply Hadamard's determinant inequality to `W` and relate to `polyDiscriminant`.
  have hhad : ‖W.det‖ ^ 2 ≤ ((d : ℝ) ^ (d + 2) / 3) * (∏ m : Fin d, M m) ^ (2 * (d - 1)) := by
    have h2 : ∏ m : Fin d, ∑ k : Fin d, ‖W m k‖ ^ 2 ≤
        ∏ m : Fin d, ((if m = j then (d : ℝ) ^ 3 / 3 else (d : ℝ)) * (M m) ^ (2 * (d - 1))) :=
      Finset.prod_le_prod₀ (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun m _ ↦ by
        split_ifs with hmj
        · subst hmj; exact hrow_j
        · exact hrow_ne m hmj
    have h3 : (∏ m : Fin d, (if m = j then (d : ℝ) ^ 3 / 3 else (d : ℝ))) =
      (d : ℝ) ^ (d + 2) / 3 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hrest : ∏ m ∈ Finset.univ.erase j, (if m = j then (d : ℝ) ^ 3 / 3 else (d : ℝ)) =
          (d : ℝ) ^ (d - 1) := by
        calc ∏ m ∈ Finset.univ.erase j, (if m = j then (d : ℝ) ^ 3 / 3 else (d : ℝ))
            = ∏ _m ∈ Finset.univ.erase j, (d : ℝ) := Finset.prod_congr rfl fun m hm ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hm)
          _ = (d : ℝ) ^ (d - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin]
      rw [hrest, div_mul_eq_mul_div, ← pow_add, show 3 + (d - 1) = d + 2 by omega]
    calc ‖W.det‖ ^ 2 ≤ ∏ m : Fin d, ∑ k : Fin d, ‖W m k‖ ^ 2 :=
      hadamard_det_sq_le_prod_sum_norm_sq W
      _ ≤ ∏ m : Fin d, ((if m = j then (d : ℝ) ^ 3 / 3 else (d : ℝ)) * (M m) ^ (2 * (d - 1))) := h2
      _ = ((d : ℝ) ^ (d + 2) / 3) * (∏ m : Fin d, M m) ^ (2 * (d - 1)) := by
          rw [Finset.prod_mul_distrib, h3, Finset.prod_pow]
  have hdisc_sq : ‖polyDiscriminant p.leadingCoeff α‖ ≤
      ‖α j - α i‖ ^ 2 * ((d : ℝ) ^ (d + 2) / 3) * p.mahlerMeasure ^ (2 * (d - 1)) := by
    rw [polyDiscriminant_eq_vandermonde_det_sq, show Matrix.vandermonde α = V from rfl,
      hdet_eq, norm_mul, norm_pow, norm_pow, norm_mul, mul_pow, show 2 * d - 2 =
        2 * (d - 1) by omega]
    calc ‖p.leadingCoeff‖ ^ (2 * (d - 1)) * (‖α j - α i‖ ^ 2 * ‖W.det‖ ^ 2)
        = ‖α j - α i‖ ^ 2 * (‖p.leadingCoeff‖ ^ (2 * (d - 1)) * ‖W.det‖ ^ 2) := by ring
      _ ≤ ‖α j - α i‖ ^ 2 * (‖p.leadingCoeff‖ ^ (2 * (d - 1)) *
            (((d : ℝ) ^ (d + 2) / 3) * (∏ m : Fin d, M m) ^ (2 * (d - 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hhad (pow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
      _ = ‖α j - α i‖ ^ 2 * ((d : ℝ) ^ (d + 2) / 3) * p.mahlerMeasure ^ (2 * (d - 1)) := by
          rw [mahlerMeasure_eq_of_factorization α hfac, mul_pow]; ring
  -- Step 4: Take square roots and rearrange into Mahler's lower bound on `‖α j - α i‖`.
  have hd_pos : (0 : ℝ) < d := by positivity
  have hmp : 0 < p.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hp
  have hsqrt : Real.sqrt ‖polyDiscriminant p.leadingCoeff α‖ ≤
      ‖α j - α i‖ * ((d : ℝ) ^ (((d : ℝ) + 2) / 2) / Real.sqrt 3) * p.mahlerMeasure ^ (d - 1) := by
    have hsq := Real.sqrt_le_sqrt hdisc_sq
    have hpow_d : Real.sqrt ((d : ℝ) ^ (d + 2)) = (d : ℝ) ^ (((d : ℝ) + 2) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; push_cast; ring_nf
    have hpow_m : Real.sqrt (p.mahlerMeasure ^ (2 * (d - 1))) = p.mahlerMeasure ^ (d - 1) := by
      rw [mul_comm 2 (d - 1), pow_mul, Real.sqrt_sq (pow_nonneg hmp.le _)]
    rwa [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by positivity)), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (pow_nonneg hd_pos.le _), hpow_d, hpow_m] at hsq
  have hdiv := (div_le_iff₀ (pow_pos hmp (d - 1))).mpr hsqrt
  have hcancel : Real.sqrt 3 * (d : ℝ) ^ (-(((d : ℝ) + 2) / 2)) *
      ((d : ℝ) ^ (((d : ℝ) + 2) / 2) / Real.sqrt 3) = 1 := by
    rw [Real.rpow_neg hd_pos.le]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hdr : (d : ℝ) ^ (((d : ℝ) + 2) / 2) ≠ 0 := by positivity
    field_simp [h3, hdr]
  calc Real.sqrt 3 * (d : ℝ) ^ (-(((d : ℝ) + 2) / 2)) *
        (Real.sqrt ‖polyDiscriminant p.leadingCoeff α‖ / p.mahlerMeasure ^ (d - 1))
      ≤ Real.sqrt 3 * (d : ℝ) ^ (-(((d : ℝ) + 2) / 2)) *
          (‖α j - α i‖ * ((d : ℝ) ^ (((d : ℝ) + 2) / 2) / Real.sqrt 3)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = ‖α j - α i‖ * (Real.sqrt 3 * (d : ℝ) ^ (-(((d : ℝ) + 2) / 2)) *
          ((d : ℝ) ^ (((d : ℝ) + 2) / 2) / Real.sqrt 3)) := by ring
    _ = ‖α j - α i‖ := by rw [hcancel, mul_one]

/-- **Mahler's discriminant root-separation lower bound.** For any nonzero complex polynomial $p$
of degree $d \ge 2$ factoring as $p = a_d \prod_{i=1}^d (X - \alpha_i)$, any two distinct indices
$i \neq j$ satisfy
$\sqrt{3}\, d^{-(d+2)/2} \sqrt{|\mathrm{Disc}(p)|} / M(p)^{d-1} \le \|\alpha_i - \alpha_j\|$. -/
theorem mignotteMahler_minimumRootSeparation_lowerBound {d : ℕ} (hd : 2 ≤ d)
    {p : ℂ[X]} (hp : p ≠ 0) (α : Fin d → ℂ)
    (hfac : p = C p.leadingCoeff * ∏ i : Fin d, (X - C (α i)))
    {i j : Fin d} (hij : i ≠ j) :
    Real.sqrt 3 * (d : ℝ) ^ (-(((d : ℝ) + 2) / 2)) *
      (Real.sqrt ‖polyDiscriminant p.leadingCoeff α‖ / p.mahlerMeasure ^ (d - 1)) ≤
      ‖α i - α j‖ := by
  rcases le_total ‖α i‖ ‖α j‖ with hle | hle
  · rw [norm_sub_rev]; exact mignotteMahler_aux hd hp α hfac hij hle
  · exact mignotteMahler_aux hd hp α hfac hij.symm hle

/-- **Mignotte's $\ell^2$-norm root-separation lower bound.** Combining Mahler's separation bound
with Landau's inequality $M(p) \le \|p\|_2$ gives an explicit coefficient-norm lower bound on
minimum root separation. -/
theorem mignotte_l2_minimumRootSeparation_lowerBound {d : ℕ} (hd : 2 ≤ d)
    {p : ℂ[X]} (hp : p ≠ 0) (α : Fin d → ℂ)
    (hfac : p = C p.leadingCoeff * ∏ i : Fin d, (X - C (α i)))
    {i j : Fin d} (hij : i ≠ j) :
    Real.sqrt 3 * (d : ℝ) ^ (-(((d : ℝ) + 2) / 2)) *
      (Real.sqrt ‖polyDiscriminant p.leadingCoeff α‖ /
        (Real.sqrt (∑ k ∈ p.support, ‖p.coeff k‖ ^ 2)) ^ (d - 1)) ≤
      ‖α i - α j‖ := by
  have hmahler := mignotteMahler_minimumRootSeparation_lowerBound hd hp α hfac hij
  have hmp : 0 < p.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hp
  have hpow_le : p.mahlerMeasure ^ (d - 1) ≤
      (Real.sqrt (∑ k ∈ p.support, ‖p.coeff k‖ ^ 2)) ^ (d - 1) :=
    pow_le_pow_left₀ hmp.le (Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff p) (d - 1)
  have hdiv_le :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg ‖polyDiscriminant p.leadingCoeff α‖)
      (pow_pos hmp (d - 1)) hpow_le
  exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans hmahler

/-! ### Part V: Concrete Non-Vacuity Examples -/

/-- Non-vacuity of Descartes's rule on $p(X) = X^2 - 2$: one sign variation and one positive
real root. -/
theorem descartes_example_X_sq_sub_two :
    descartesSignVariations (X ^ 2 - C (2 : ℝ)) = 1 ∧
      posRealRootCount (X ^ 2 - C (2 : ℝ)) = 1 := by
  set p : ℝ[X] := X ^ 2 - C (2 : ℝ)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    rw [sub_eq_add_neg, ← map_neg, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  have hp : p ≠ 0 :=
    fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; exact absurd hdeg (by decide)
  have hv : descartesSignVariations p = 1 := by
    rw [descartesSignVariations_def, hdeg]
    have hlist : (List.range 3).map p.coeff = [-2, 0, 1] := by
      simp [List.range_succ, p, Polynomial.coeff_X_pow]
    rw [hlist, List.signVariations_cons_zero_cons,
      List.signVariations_cons_cons_of_ne_zero [] (by norm_num) (by norm_num),
      List.signVariations_singleton, sign_neg (by norm_num), sign_pos (by norm_num)]
    decide
  exact ⟨hv, posRealRootCount_eq_one_of_signVariations_eq_one hp hv⟩

/-- Non-vacuity of the VCA one-variation certificate on $(1, 2)$ for $p(X) = X^2 - 2$. -/
theorem vca_example_X_sq_sub_two_Ioo_one_two :
    (∃! x : ℝ, x ∈ Set.Ioo (1 : ℝ) 2 ∧ (X ^ 2 - C (2 : ℝ)).IsRoot x) ∧
      ∀ x ∈ Set.Ioo (1 : ℝ) 2, (X ^ 2 - C (2 : ℝ)).IsRoot x →
        (X ^ 2 - C (2 : ℝ)).rootMultiplicity x = 1 := by
  set p : ℝ[X] := X ^ 2 - C (2 : ℝ)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    rw [sub_eq_add_neg, ← map_neg, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  have hp : p ≠ 0 :=
    fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; exact absurd hdeg (by decide)
  have hmob : vcaMobiusPoly 1 2 p = C (-1 : ℝ) + C (2 : ℝ) * X ^ 2 := by
    rw [vcaMobiusPoly_def, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hc0 : p.coeff 0 = -2 := by simp [p]
    have hc1 : p.coeff 1 = 0 := by simp [p, Polynomial.coeff_X_pow]
    have hc2 : p.coeff 2 = 1 := by simp [p, Polynomial.coeff_X_pow]
    rw [hc0, hc1, hc2]
    simp only [map_zero, map_one, zero_mul, add_zero, one_mul, pow_zero, pow_one, mul_one,
      Nat.sub_zero, Nat.sub_self, map_neg, map_ofNat]
    ring
  have hv : descartesSignVariations (vcaMobiusPoly 1 2 p) = 1 := by
    rw [hmob]
    set q : ℝ[X] := C (-1 : ℝ) + C (2 : ℝ) * X ^ 2
    have hqdeg : q.natDegree = 2 := by
      dsimp [q]
      rw [add_comm, Polynomial.natDegree_add_C,
        Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), Polynomial.natDegree_X_pow]
    have hq0 : q.coeff 0 = -1 := by simp [q]
    have hq1 : q.coeff 1 = 0 := by simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hq2 : q.coeff 2 = 2 := by simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rw [descartesSignVariations_def, hqdeg]
    have hlist : (List.range 3).map q.coeff = [-1, 0, 2] := by
      simp [List.range_succ, hq0, hq1, hq2]
    rw [hlist, List.signVariations_cons_zero_cons,
      List.signVariations_cons_cons_of_ne_zero [] (by norm_num) (by norm_num),
      List.signVariations_singleton, sign_neg (by norm_num), sign_pos (by norm_num)]
    decide
  exact existsUnique_simple_root_Ioo_of_vcaMobiusPoly_signVariations_eq_one hp (by norm_num) hv

/-- Non-vacuity of the combined Cauchy–Fujiwara root bound on $p(X) = X - 3$. -/
theorem cauchyFujiwara_example_X_sub_three :
    cauchyRootBound (X - C (3 : ℝ)) = 4 ∧ (X - C (3 : ℝ)).fujiwaraBound = 3 ∧
      ‖(3 : ℝ)‖ ≤ min (cauchyRootBound (X - C (3 : ℝ))) (X - C (3 : ℝ)).fujiwaraBound := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cauchyRootBound_X_sub_C]; norm_num
  · rw [Polynomial.fujiwaraBound_X_sub_C]; norm_num
  · exact cauchyFujiwara_rootModulus_upperBound (Polynomial.X_sub_C_ne_zero 3) (by simp)

/-- Non-vacuity of Mahler's separation bound on $p(X) = X^2 - 1$ with roots $\alpha = (1, -1)$. -/
theorem mignotteMahler_example_X_sq_sub_one :
    let p : ℂ[X] := X ^ 2 - 1
    let α : Fin 2 → ℂ := ![1, -1]
    Real.sqrt 3 * (2 : ℝ) ^ (-(((2 : ℝ) + 2) / 2)) *
      (Real.sqrt ‖polyDiscriminant p.leadingCoeff α‖ / p.mahlerMeasure ^ (2 - 1)) ≤
      ‖α 0 - α 1‖ := by
  intro p α
  have hp : p ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun f : ℂ[X] ↦ f.eval 0) h0
    simp [p] at h
  have hlc : p.leadingCoeff = 1 := by
    have hmon : p.Monic := by
      dsimp [p]
      rw [sub_eq_add_neg, ← map_one C, ← map_neg]
      exact (Polynomial.monic_X_pow 2).add_of_left
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_C_lt.trans (by norm_num))
    exact hmon.leadingCoeff
  have hfac : p = C p.leadingCoeff * ∏ i : Fin 2, (X - C (α i)) := by
    rw [hlc, map_one, one_mul, Fin.prod_univ_two]
    dsimp [p, α]
    simp only [map_one, map_neg]
    ring
  exact mignotteMahler_minimumRootSeparation_lowerBound (by decide) hp α hfac (by decide)

end PaperLib.Data.Real.Descartes
