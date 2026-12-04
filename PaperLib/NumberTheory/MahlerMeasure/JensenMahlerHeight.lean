module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Jensen's Formula, Mahler Measure Invariance, Reciprocal Polynomials, and Weil Height

This module develops foundational properties of the Mahler measure of complex, integer, and
algebraic-number polynomials directly on top of Mathlib's `Polynomial.mahlerMeasure`, TauCeti's
`TauCeti.mahlerMeasure`, and `NumberField.absLogHeight₁`.

## Main definitions and results

* `PaperLib.Polynomial.IsReciprocal`: predicate `p.reverse = p ∨ p.reverse = -p` for
  self-reciprocal and anti-reciprocal polynomials, with a complete simp API and the unit-circle
  root criterion `PaperLib.Polynomial.norm_ne_one_of_irreducible_not_isReciprocal`.
* `PaperLib.Polynomial.logMahlerMeasure_eq_jensen_integral` and
  `PaperLib.Polynomial.mahlerMeasure_eq_exp_jensen_integral`: explicit `[0, 2π]` exponential
  forms of Jensen's integral formula.
* `PaperLib.Polynomial.mahlerMeasure_int_le_sqrt_sum_sq`: Landau's `L²` upper bound for integer
  polynomials.
* `PaperLib.Polynomial.mahlerMeasure_reverse_eq`, `PaperLib.Polynomial.mahlerMeasure_reflect`,
  `PaperLib.Polynomial.mahlerMeasure_reverse_int`,
  `PaperLib.Polynomial.mahlerMeasure_comp_X_pow`: invariance of Mahler measure under polynomial
  reversal, reflection, complex conjugation, and monomial substitution `X ↦ X ^ k`.
* `PaperLib.NumberField.mahlerMeasure_eq_minpoly_int`,
  `PaperLib.NumberField.mahlerMeasure_inv_eq`, and
  `PaperLib.NumberField.log_mahlerMeasure_eq_finrank_mul_absLogHeight₁`: integer
  minimal-polynomial evaluation, reciprocal invariance `M(α⁻¹) = M(α)`, and exact Weil-height
  identity `log M(α) = [ℚ(α) : ℚ] * h(α)`.
* `PaperLib.NumberField.mahlerMeasure_pow_natDegree_eq` and
  `PaperLib.NumberField.mahlerMeasure_pow_eq_of_natDegree_eq`: exact power scaling of
  algebraic-number Mahler measure.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4,
  Cambridge University Press, 2006, Chapter 1.6.
-/

open scoped Polynomial Real
open Complex

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Basic Mahler measure symmetries and Jensen / Landau API -/

/-- Negating a complex polynomial preserves its Mahler measure. -/
theorem mahlerMeasure_neg (p : ℂ[X]) : (-p).mahlerMeasure = p.mahlerMeasure := by
  have h : (-p : ℂ[X]) = C (-1 : ℂ) * p := by simp
  rw [h, mahlerMeasure_mul, mahlerMeasure_const]
  simp

/-- Negating a complex polynomial preserves its logarithmic Mahler measure. -/
theorem logMahlerMeasure_neg (p : ℂ[X]) : (-p).logMahlerMeasure = p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure,
    mahlerMeasure_neg]

/-- Complex-conjugating the coefficients of a polynomial preserves its Mahler measure. -/
theorem mahlerMeasure_map_starRingEnd (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    have hlc : (p.map (starRingEnd ℂ)).leadingCoeff = starRingEnd ℂ p.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective (starRingEnd ℂ).injective p
    have hroots : (p.map (starRingEnd ℂ)).roots = p.roots.map (starRingEnd ℂ) := by
      have hsplit : p.Splits := IsAlgClosed.splits p
      have h1 := hsplit.eq_prod_roots
      have h2 : p.map (starRingEnd ℂ) =
          C (starRingEnd ℂ p.leadingCoeff) *
            ((p.roots.map (starRingEnd ℂ)).map fun a ↦ X - C a).prod := by
        conv_lhs => rw [h1]
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
          Multiset.map_map, Multiset.map_map]
        congr 2
        refine Multiset.map_congr rfl fun a _ ↦ ?_
        simp
      have hne : starRingEnd ℂ p.leadingCoeff ≠ 0 := by
        simp [Polynomial.leadingCoeff_ne_zero.mpr hp]
      rw [h2, Polynomial.roots_C_mul _ hne, Polynomial.roots_multiset_prod_X_sub_C]
    rw [hlc, hroots, Multiset.map_map]
    simp only [Function.comp_def, Complex.norm_conj]

/-- Complex-conjugating the coefficients preserves the logarithmic Mahler measure. -/
theorem logMahlerMeasure_map_starRingEnd (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).logMahlerMeasure = p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure,
    mahlerMeasure_map_starRingEnd]

/-- Explicit `[0, 2π]` exponential-integral form of Jensen's formula for `logMahlerMeasure`. -/
theorem logMahlerMeasure_eq_jensen_integral (p : ℂ[X]) :
    p.logMahlerMeasure =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖p.eval (Complex.exp (θ * Complex.I))‖ := by
  rw [logMahlerMeasure_def, Real.circleAverage_def]
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]

/-- Explicit exponential-integral form of Jensen's formula for a nonzero polynomial. -/
theorem mahlerMeasure_eq_exp_jensen_integral {p : ℂ[X]} (hp : p ≠ 0) :
    p.mahlerMeasure =
      Real.exp ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖p.eval (Complex.exp (θ * Complex.I))‖) := by
  rw [← logMahlerMeasure_eq_jensen_integral, logMahlerMeasure_eq_log_MahlerMeasure,
    Real.exp_log (mahlerMeasure_pos_of_ne_zero hp)]

/-- Landau's `L²` upper bound for integer polynomials. -/
theorem mahlerMeasure_int_le_sqrt_sum_sq (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      √(∑ i ∈ p.support, ((p.coeff i : ℝ) ^ 2)) := by
  have h := mahlerMeasure_le_sqrt_sum_sq_norm_coeff (p.map (Int.castRingHom ℂ))
  refine h.trans_eq ?_
  congr 1
  have hsupp : (p.map (Int.castRingHom ℂ)).support = p.support :=
    Polynomial.support_map_of_injective p Int.cast_injective
  rw [hsupp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast, sq_abs]

/-- The constant term of a complex polynomial is bounded in norm by its Mahler measure. -/
theorem norm_coeff_zero_le_mahlerMeasure_eq (p : ℂ[X]) : ‖p.coeff 0‖ ≤ p.mahlerMeasure := by
  have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 p
  simpa using h

/-- The constant term of an integer polynomial is bounded in absolute value by its Mahler
measure. -/
theorem abs_coeff_zero_le_mahlerMeasure_int (p : ℤ[X]) :
    (|(p.coeff 0 : ℝ)|) ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h := norm_coeff_zero_le_mahlerMeasure_eq (p.map (Int.castRingHom ℂ))
  simpa [Polynomial.coeff_map, Complex.norm_intCast] using h

/-- Powers of a complex polynomial satisfy `(p ^ k).mahlerMeasure = p.mahlerMeasure ^ k`. -/
theorem mahlerMeasure_pow_eq (p : ℂ[X]) (k : ℕ) :
    (p ^ k).mahlerMeasure = p.mahlerMeasure ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, mahlerMeasure_mul, ih]

/-- Reversal of a complex polynomial preserves its Mahler measure. -/
theorem mahlerMeasure_reverse_eq (p : ℂ[X]) : p.reverse.mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hsplit : p.Splits := IsAlgClosed.splits p
    have h1 := hsplit.eq_prod_roots
    have hrev_prod : ∀ s : Multiset ℂ,
        ((s.map fun a : ℂ ↦ X - C a).prod).reverse.mahlerMeasure =
          (s.map fun a : ℂ ↦ max 1 ‖a‖).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain,
          mahlerMeasure_mul, ih, Multiset.map_cons, Multiset.prod_cons]
        congr 1
        have hlin : (X - C a : ℂ[X]).reverse = C (-a) * X + C 1 := by
          have hdeg : (X - C a : ℂ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C a
          ext k
          rw [Polynomial.coeff_reverse, hdeg]
          match k with
          | 0 => simp [Polynomial.revAt_le]
          | 1 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
          | k + 2 =>
            rw [Polynomial.revAt_eq_self_of_lt (by omega)]
            simp [Polynomial.coeff_X, Polynomial.coeff_one]
        rw [hlin, mahlerMeasure_C_mul_X_add_C, norm_neg, norm_one, max_comm]
    conv_lhs => rw [h1]
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, mahlerMeasure_mul,
      mahlerMeasure_const, hrev_prod, ← mahlerMeasure_eq_leadingCoeff_mul_prod_roots]

/-- Reversal of a complex polynomial preserves its logarithmic Mahler measure. -/
theorem logMahlerMeasure_reverse_eq (p : ℂ[X]) :
    p.reverse.logMahlerMeasure = p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure,
    mahlerMeasure_reverse_eq]

/-- Reflection at any `N ≥ p.natDegree` preserves the Mahler measure. -/
theorem mahlerMeasure_reflect (p : ℂ[X]) {N : ℕ} (hN : p.natDegree ≤ N) :
    (p.reflect N).mahlerMeasure = p.mahlerMeasure := by
  have hrel : p.reflect N = p.reverse * X ^ (N - p.natDegree) := by
    ext k
    rw [Polynomial.coeff_reflect, Polynomial.coeff_mul_X_pow']
    by_cases hk : N - p.natDegree ≤ k
    · simp only [hk, ↓reduceIte, Polynomial.coeff_reverse]
      by_cases hkN : k ≤ N
      · rw [Polynomial.revAt_le hkN, Polynomial.revAt_le (by omega)]
        congr 1; omega
      · have h1 : N < k := by omega
        have h2 : p.natDegree < k - (N - p.natDegree) := by omega
        rw [Polynomial.revAt_eq_self_of_lt h1, Polynomial.revAt_eq_self_of_lt h2,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt h2]
    · simp only [hk, ↓reduceIte]
      have hkN : k ≤ N := by omega
      rw [Polynomial.revAt_le hkN]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hX : (X : ℂ[X]).mahlerMeasure = 1 := by
    simpa using mahlerMeasure_X_sub_C (0 : ℂ)
  rw [hrel, mahlerMeasure_mul, mahlerMeasure_reverse_eq, mahlerMeasure_pow_eq, hX, one_pow,
    mul_one]

/-- Reversal of an integer polynomial commutes with casting to `ℂ[X]` and preserves the Mahler
measure. -/
theorem mahlerMeasure_reverse_int (p : ℤ[X]) :
    (p.reverse.map (Int.castRingHom ℂ)).mahlerMeasure =
      (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hmap : p.reverse.map (Int.castRingHom ℂ) = (p.map (Int.castRingHom ℂ)).reverse := by
    rw [Polynomial.reverse, Polynomial.reverse, ← Polynomial.reflect_map,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  rw [hmap, mahlerMeasure_reverse_eq]

/-- Substituting `X ^ k` (`k > 0`) into a linear factor `X - C z` preserves its Mahler measure. -/
private theorem mahlerMeasure_X_pow_sub_C (z : ℂ) {k : ℕ} (hk : 0 < k) :
    (X ^ k - C z : ℂ[X]).mahlerMeasure = max 1 ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp only [map_zero, sub_zero, norm_zero, max_eq_left zero_le_one,
      mahlerMeasure_pow_eq]
    have hX : (X : ℂ[X]).mahlerMeasure = 1 := by
      simpa using mahlerMeasure_X_sub_C (0 : ℂ)
    rw [hX, one_pow]
  · have hdeg : (X ^ k - C z : ℂ[X]).natDegree = k := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow k
      · simp [hk]
    have hmonic : (X ^ k - C z : ℂ[X]).Monic := by
      simpa using (Polynomial.monic_X_pow k).sub_of_left
        (show (C z : ℂ[X]).degree < (X ^ k : ℂ[X]).degree by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hk))
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmonic.leadingCoeff, norm_one, one_mul]
    have hcard : (X ^ k - C z : ℂ[X]).roots.card = k := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
    have hroot_norm : ∀ w ∈ (X ^ k - C z : ℂ[X]).roots, ‖w‖ = ‖z‖ ^ ((k : ℝ)⁻¹) := by
      intro w hw
      have hne : (X ^ k - C z : ℂ[X]) ≠ 0 := hmonic.ne_zero
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hw
      have hpow : ‖w‖ ^ k = ‖z‖ := by rw [← norm_pow, hw]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      calc ‖w‖ = (‖w‖ ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) := by
            rw [← Real.rpow_mul (norm_nonneg w), mul_inv_cancel₀ hk0, Real.rpow_one]
        _ = (‖w‖ ^ k) ^ ((k : ℝ)⁻¹) := by rw [Real.rpow_natCast]
        _ = ‖z‖ ^ ((k : ℝ)⁻¹) := by rw [hpow]
    have hprod_eq :
        ((X ^ k - C z : ℂ[X]).roots.map fun a ↦ max 1 ‖a‖).prod =
          (max 1 (‖z‖ ^ ((k : ℝ)⁻¹))) ^ k := by
      have hmap : ((X ^ k - C z : ℂ[X]).roots.map fun a ↦ max 1 ‖a‖) =
          Multiset.replicate k (max 1 (‖z‖ ^ ((k : ℝ)⁻¹))) := by
        rw [Multiset.eq_replicate]
        refine ⟨by simp [hcard], fun r hr ↦ ?_⟩
        rcases Multiset.mem_map.mp hr with ⟨w, hw, rfl⟩
        rw [hroot_norm w hw]
      rw [hmap, Multiset.prod_replicate]
    rw [hprod_eq]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    by_cases h1 : 1 ≤ ‖z‖
    · have h1' : 1 ≤ ‖z‖ ^ ((k : ℝ)⁻¹) :=
        Real.one_le_rpow h1 (inv_nonneg.mpr hk_pos.le)
      rw [max_eq_right h1', max_eq_right h1, ← Real.rpow_natCast,
        ← Real.rpow_mul hpos.le, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    · push Not at h1
      have h1' : ‖z‖ ^ ((k : ℝ)⁻¹) ≤ 1 :=
        Real.rpow_le_one hpos.le h1.le (inv_nonneg.mpr hk_pos.le)
      rw [max_eq_left h1', max_eq_left h1.le, one_pow]

/-- Monomial substitution `p(X ^ k)` (`k > 0`) preserves the Mahler measure. -/
theorem mahlerMeasure_comp_X_pow (p : ℂ[X]) {k : ℕ} (hk : 0 < k) :
    (p.comp (X ^ k)).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hsplit : p.Splits := IsAlgClosed.splits p
    have h1 := hsplit.eq_prod_roots
    conv_lhs => rw [h1]
    rw [Polynomial.mul_comp, Polynomial.C_comp, mahlerMeasure_mul, mahlerMeasure_const]
    have hprod_comp :
        (p.roots.map fun a ↦ X - C a).prod.comp (X ^ k) =
          (p.roots.map fun a ↦ (X ^ k - C a : ℂ[X])).prod := by
      rw [Polynomial.multiset_prod_comp, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a _ ↦ ?_
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [hprod_comp, prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map]
    have hmap : (p.roots.map ((fun q : ℂ[X] ↦ q.mahlerMeasure) ∘ fun a ↦ X ^ k - C a)) =
        p.roots.map (fun a ↦ max 1 ‖a‖) :=
      Multiset.map_congr rfl fun a _ ↦ mahlerMeasure_X_pow_sub_C a hk
    rw [hmap, ← mahlerMeasure_eq_leadingCoeff_mul_prod_roots]

/-- Monomial substitution `p(X ^ k)` (`k > 0`) preserves the logarithmic Mahler measure. -/
theorem logMahlerMeasure_comp_X_pow (p : ℂ[X]) {k : ℕ} (hk : 0 < k) :
    (p.comp (X ^ k)).logMahlerMeasure = p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure,
    mahlerMeasure_comp_X_pow p hk]

/-! ### Reciprocal polynomials -/

/-- A polynomial `p` over a ring `R` is *reciprocal* (self-reciprocal or anti-reciprocal) if its
reversal satisfies `p.reverse = p` or `p.reverse = -p`. -/
def IsReciprocal {R : Type*} [Ring R] (p : R[X]) : Prop :=
  p.reverse = p ∨ p.reverse = -p

theorem isReciprocal_def {R : Type*} [Ring R] (p : R[X]) :
    IsReciprocal p ↔ p.reverse = p ∨ p.reverse = -p := Iff.rfl

@[simp]
theorem isReciprocal_zero {R : Type*} [Ring R] : IsReciprocal (0 : R[X]) :=
  Or.inl Polynomial.reverse_zero

@[simp]
theorem isReciprocal_C {R : Type*} [Ring R] (r : R) : IsReciprocal (C r) :=
  Or.inl (Polynomial.reverse_C r)

@[simp]
theorem isReciprocal_one {R : Type*} [Ring R] : IsReciprocal (1 : R[X]) := by
  simpa using isReciprocal_C (1 : R)

@[simp]
theorem isReciprocal_neg {R : Type*} [Ring R] {p : R[X]} :
    IsReciprocal (-p) ↔ IsReciprocal p := by
  simp only [IsReciprocal, Polynomial.reverse_neg, neg_eq_iff_eq_neg, neg_neg]

@[simp]
theorem isReciprocal_X_sub_one {R : Type*} [Ring R] : IsReciprocal (X - 1 : R[X]) := by
  right
  by_cases h1 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · have hdeg : (X - 1 : R[X]).natDegree = 1 := by
      have : Nontrivial R := ⟨⟨1, 0, h1⟩⟩
      exact Polynomial.natDegree_X_sub_C 1
    ext k
    rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_neg, Polynomial.coeff_sub,
      Polynomial.coeff_sub]
    match k with
    | 0 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
    | 1 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
    | k + 2 =>
      rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]

@[simp]
theorem isReciprocal_X_add_one {R : Type*} [Ring R] : IsReciprocal (X + 1 : R[X]) := by
  left
  by_cases h1 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · have hdeg : (X + 1 : R[X]).natDegree = 1 := by
      have : Nontrivial R := ⟨⟨1, 0, h1⟩⟩
      exact Polynomial.natDegree_X_add_C 1
    ext k
    rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_add]
    match k with
    | 0 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
    | 1 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
    | k + 2 =>
      rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]

@[simp]
theorem not_isReciprocal_X {R : Type*} [Ring R] [Nontrivial R] : ¬ IsReciprocal (X : R[X]) := by
  intro h
  have hrev : (X : R[X]).reverse = 1 := by
    rw [Polynomial.reverse, Polynomial.natDegree_X, Polynomial.reflect_one_X]
  rcases h with h | h
  · rw [hrev] at h
    have := congr_arg (fun q : R[X] ↦ q.coeff 0) h
    simp at this
  · rw [hrev] at h
    have := congr_arg (fun q : R[X] ↦ q.coeff 0) h
    simp at this

theorem IsReciprocal.reverse_eq_self_of_eval_one_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {p : R[X]} (hr : IsReciprocal p) (h1 : p.eval 1 ≠ 0) : p.reverse = p := by
  rcases hr with h | h
  · exact h
  · exfalso
    have : Invertible (1 : R) := invertibleOne
    have hev : p.reverse.eval 1 = p.eval 1 := by
      have hmul := Polynomial.eval₂_reverse_mul_pow (RingHom.id R) (1 : R) p
      simpa only [Polynomial.eval₂_id, invOf_one, one_pow, mul_one] using hmul
    rw [h, Polynomial.eval_neg] at hev
    have h2 : (2 : R) * p.eval 1 = 0 := by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]
      exact hev.symm
    rcases mul_eq_zero.mp h2 with h20 | hp1
    · exact absurd h20 two_ne_zero
    · exact h1 hp1

theorem IsReciprocal.coeff_zero_ne_zero {R : Type*} [Ring R] {p : R[X]} (hr : IsReciprocal p)
    (hp : p ≠ 0) : p.coeff 0 ≠ 0 := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rcases hr with h | h
  · rw [← h, Polynomial.coeff_zero_reverse]
    exact hlc
  · intro h0
    have := congr_arg (fun q : R[X] ↦ q.coeff 0) h
    rw [Polynomial.coeff_zero_reverse, Polynomial.coeff_neg, h0, neg_zero] at this
    exact hlc this

/-- If an irreducible monic integer polynomial `p ≠ X` shares a complex root `z` with its
reciprocal `z⁻¹`, then `p` is reciprocal. -/
theorem isReciprocal_of_irreducible_of_aeval_inv {p : ℤ[X]} (hmonic : p.Monic)
    (hirr : Irreducible p) (hX : p ≠ X) {z : ℂ} (hz : aeval z p = 0) (hzinv : aeval z⁻¹ p = 0) :
    IsReciprocal p := by
  have hz0 : z ≠ 0 := by
    intro h0
    subst h0
    have hcoeff0 : p.coeff 0 = 0 := by
      have := hz
      simp only [aeval_def, eval₂_at_zero, eq_intCast, Int.cast_eq_zero] at this
      exact this
    have hXdvd : X ∣ p := Polynomial.X_dvd_iff.mpr hcoeff0
    rcases hXdvd with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with hXu | hqu
    · exact Polynomial.not_isUnit_X hXu
    · have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hqlc : q.leadingCoeff = 1 := by
        have hlc := congr_arg Polynomial.leadingCoeff hq
        rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
          one_mul] at hlc
        exact hlc.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
        have hc0 : q.coeff 0 = 1 := by
          rw [← hqdeg, ← Polynomial.leadingCoeff, hqlc]
        rw [hc0, map_one]
      rw [hq1, mul_one] at hq
      exact hX hq
  -- `z` is a root of `p.reverse`
  have hrev_root : aeval z p.reverse = 0 := by
    have : Invertible z := invertibleOfNonzero hz0
    have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
    have hmul : eval₂ (algebraMap ℤ ℂ) z p.reverse * (z⁻¹) ^ p.natDegree =
        eval₂ (algebraMap ℤ ℂ) z⁻¹ p := by
      have h' := Polynomial.eval₂_reverse_mul_pow (algebraMap ℤ ℂ) z⁻¹ p
      simpa [invOf_eq_inv] using h'
    have hrz : aeval z p.reverse * (z⁻¹) ^ p.natDegree = 0 := by
      rw [aeval_def]
      exact hmul.trans (by rwa [← aeval_def])
    exact (mul_eq_zero.mp hrz).resolve_right (pow_ne_zero _ (inv_ne_zero hz0))
  -- `p` is the integer minimal polynomial of `z`, hence `p ∣ p.reverse` in `ℤ[X]`
  have hint : IsIntegral ℤ z := ⟨p, hmonic, by simpa [aeval_def] using hz⟩
  have hmin : minpoly ℤ z = p := by
    have hprim : p.IsPrimitive := hmonic.isPrimitive
    have hirr_rat : Irreducible (p.map (algebraMap ℤ ℚ)) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hirr
    have hmin_rat : minpoly ℚ z = p.map (algebraMap ℤ ℚ) := by
      have hmon_rat : (p.map (algebraMap ℤ ℚ)).Monic := hmonic.map _
      have hz_rat : aeval z (p.map (algebraMap ℤ ℚ)) = 0 := by
        rw [aeval_map_algebraMap, hz]
      exact (minpoly.eq_of_irreducible_of_monic hirr_rat hz_rat hmon_rat).symm
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) <| by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hmin_rat]
  have hdvd : p ∣ p.reverse := by
    have hdvd' : minpoly ℤ z ∣ p.reverse := minpoly.isIntegrallyClosed_dvd hint hrev_root
    rwa [hmin] at hdvd'
  -- Compare degrees and constant terms to conclude `p.reverse = ±p`
  rcases hdvd with ⟨q, hq⟩
  have hrev_ne : p.reverse ≠ 0 := Polynomial.reverse_eq_zero.not.mpr hmonic.ne_zero
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hrev_ne)
  have hqdeg : q.natDegree = 0 := by
    have h1 : p.reverse.natDegree ≤ p.natDegree := Polynomial.reverse_natDegree_le p
    have h2 : p.reverse.natDegree = p.natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hmonic.ne_zero hq_ne]
    omega
  have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  have hprod0 : p.coeff 0 * q.coeff 0 = 1 := by
    have h0 := congr_arg (fun r : ℤ[X] ↦ r.coeff 0) hq
    rw [Polynomial.coeff_zero_reverse, hmonic.leadingCoeff, Polynomial.mul_coeff_zero] at h0
    exact h0.symm
  have hqunit : q.coeff 0 = 1 ∨ q.coeff 0 = -1 :=
    Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨p.coeff 0, by rw [mul_comm, hprod0]⟩)
  rcases hqunit with h1 | hm1
  · left
    rw [hq, hqC, h1, map_one, mul_one]
  · right
    rw [hq, hqC, hm1, map_neg, map_one, mul_neg_one]

/-- Every complex root of a monic irreducible non-reciprocal integer polynomial `p ≠ X` lies off
the unit circle. -/
theorem norm_ne_one_of_irreducible_not_isReciprocal {p : ℤ[X]} (hmonic : p.Monic)
    (hirr : Irreducible p) (hnonrec : ¬ IsReciprocal p) (hX : p ≠ X) {z : ℂ}
    (hz : aeval z p = 0) : ‖z‖ ≠ 1 := by
  intro hnorm
  have hzinv : z⁻¹ = starRingEnd ℂ z := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    exact inv_eq_of_mul_eq_one_right hmul
  have hconj_root : aeval (starRingEnd ℂ z) p = 0 := by
    have h := congr_arg (starRingEnd ℂ) hz
    rw [map_zero, aeval_def, Polynomial.hom_eval₂] at h
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ :=
      RingHom.ext fun n ↦ by simp
    rw [hcomp] at h
    simpa [aeval_def] using h
  rw [← hzinv] at hconj_root
  exact hnonrec (isReciprocal_of_irreducible_of_aeval_inv hmonic hirr hX hz hconj_root)

end PaperLib.Polynomial

namespace PaperLib.NumberField

/-! ### Algebraic-number Mahler measure, Weil height, and exact power laws -/

/-- For an algebraic integer `α`, its Mahler measure equals the Mahler measure of its integer
minimal polynomial. -/
theorem mahlerMeasure_eq_minpoly_int {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsIntegral ℤ α) :
    TauCeti.mahlerMeasure α = ((minpoly ℤ α).map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [TauCeti.mahlerMeasure_def, TauCeti.primitiveMinpoly_eq_minpoly_int hα]

/-- Exact Weil-height identity: `log M(α) = [ℚ(α) : ℚ] * h(α)` for every algebraic `α`. -/
theorem log_mahlerMeasure_eq_finrank_mul_absLogHeight₁ {F : Type*} [Field F] [CharZero F]
    {α : F} (hα : IsAlgebraic ℚ α) :
    Real.log (TauCeti.mahlerMeasure α) =
      (Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set F)) : ℝ) *
        _root_.NumberField.absLogHeight₁ α := by
  rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α,
    IntermediateField.adjoin.finrank hα.isIntegral]

/-- Reciprocal invariance of algebraic-number Mahler measure: `M(α⁻¹) = M(α)`. -/
theorem mahlerMeasure_inv_eq {F : Type*} [Field F] [CharZero F] (α : F) :
    TauCeti.mahlerMeasure α⁻¹ = TauCeti.mahlerMeasure α :=
  TauCeti.mahlerMeasure_inv α

/-- Exact general power law for algebraic-number Mahler measure:
`M(α ^ k) ^ deg(α) = M(α) ^ (k * deg(α ^ k))`. -/
theorem mahlerMeasure_pow_natDegree_eq {F : Type*} [Field F] [CharZero F] (α : F) (k : ℕ) :
    TauCeti.mahlerMeasure (α ^ k) ^ (minpoly ℚ α).natDegree =
      TauCeti.mahlerMeasure α ^ (k * (minpoly ℚ (α ^ k)).natDegree) := by
  rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow (α ^ k),
    TauCeti.mahlerMeasure_eq_absMulHeight₁_pow α,
    _root_.NumberField.absMulHeight₁_pow α k, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1
  ring

/-- Logarithmic form of the exact power law for algebraic-number Mahler measure. -/
theorem log_mahlerMeasure_pow_mul_natDegree {F : Type*} [Field F] [CharZero F] (α : F) (k : ℕ) :
    ((minpoly ℚ α).natDegree : ℝ) * Real.log (TauCeti.mahlerMeasure (α ^ k)) =
      (k : ℝ) * ((minpoly ℚ (α ^ k)).natDegree : ℝ) * Real.log (TauCeti.mahlerMeasure α) := by
  rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (α ^ k),
    TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ α,
    _root_.NumberField.absLogHeight₁_pow α k]
  ring

/-- Power law `M(α ^ k) = M(α) ^ k` whenever `α ^ k` has the same degree over `ℚ` as `α`. -/
theorem mahlerMeasure_pow_eq_of_natDegree_eq {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) {k : ℕ}
    (hdeg : (minpoly ℚ (α ^ k)).natDegree = (minpoly ℚ α).natDegree) :
    TauCeti.mahlerMeasure (α ^ k) = TauCeti.mahlerMeasure α ^ k := by
  have hpos : 0 < (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα.isIntegral
  have hpow : TauCeti.mahlerMeasure (α ^ k) ^ (minpoly ℚ α).natDegree =
      (TauCeti.mahlerMeasure α ^ k) ^ (minpoly ℚ α).natDegree := by
    rw [mahlerMeasure_pow_natDegree_eq, hdeg, pow_mul]
  have h1 : 0 ≤ TauCeti.mahlerMeasure (α ^ k) :=
    le_trans zero_le_one (TauCeti.one_le_mahlerMeasure _)
  have h2 : 0 ≤ TauCeti.mahlerMeasure α ^ k :=
    pow_nonneg (le_trans zero_le_one (TauCeti.one_le_mahlerMeasure _)) k
  exact (pow_left_inj₀ h1 h2 hpos.ne').mp hpow

end PaperLib.NumberField

/-! ### Non-vacuity and instantiated sanity witnesses -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The cyclotomic polynomial `X ^ 2 + 1` is reciprocal. -/
theorem isReciprocal_X_sq_add_one : IsReciprocal (X ^ 2 + 1 : ℤ[X]) := by
  left
  have hdeg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
    compute_degree!
  ext k
  rw [Polynomial.coeff_reverse, hdeg]
  match k with
  | 0 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
  | 1 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
  | 2 => simp [Polynomial.revAt_le, Polynomial.coeff_one]
  | k + 3 =>
    rw [Polynomial.revAt_eq_self_of_lt (by omega)]

/-- The cubic `X ^ 3 - X - 1` is not reciprocal. -/
theorem not_isReciprocal_X_cube_sub_X_sub_one : ¬ IsReciprocal (X ^ 3 - X - 1 : ℤ[X]) := by
  intro h
  have hdeg : (X ^ 3 - X - 1 : ℤ[X]).natDegree = 3 := by compute_degree!
  have hc1 : (X ^ 3 - X - 1 : ℤ[X]).coeff 1 = -1 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hc2 : (X ^ 3 - X - 1 : ℤ[X]).coeff 2 = 0 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hrc1 : (X ^ 3 - X - 1 : ℤ[X]).reverse.coeff 1 = 0 := by
    rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le (by omega)]
    simpa using hc2
  rcases h with h | h
  · have := congr_arg (fun q : ℤ[X] ↦ q.coeff 1) h
    rw [hrc1, hc1] at this
    omega
  · have := congr_arg (fun q : ℤ[X] ↦ q.coeff 1) h
    rw [hrc1, Polynomial.coeff_neg, hc1] at this
    omega

/-- The quadratic `X ^ 2 - 2` has Mahler measure `2`. -/
theorem mahlerMeasure_X_sq_sub_two : (X ^ 2 - 2 : ℂ[X]).mahlerMeasure = 2 := by
  have h : (X ^ 2 - 2 : ℂ[X]) = (X - C (2 : ℂ)).comp (X ^ 2) := by
    simp [Polynomial.sub_comp, Polynomial.X_comp, map_ofNat]
  rw [h, mahlerMeasure_comp_X_pow _ (by norm_num), mahlerMeasure_X_sub_C]
  norm_num

end PaperLib.Polynomial
