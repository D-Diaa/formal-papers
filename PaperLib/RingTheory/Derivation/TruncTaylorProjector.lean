/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Derivation.TruncHigherDerivation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Iterative Taylor Projectors and Garcia–Voloch Wronskian Descent

This module constructs the iterative Taylor retraction
`Algebra.TruncHigherDerivation.taylorProjector` onto `constSubalgebra D` together with the
truncated polynomial decomposition `taylorProjectorEquivTrunc`, proves Garcia–Voloch
linear-relation Wronskian descent over arbitrary commutative rings, and provides concrete
characteristic-`2` and non-iterative characteristic-`3` sharpness witnesses. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Algebra.TruncHigherDerivation.taylorProjector`: the iterative Taylor retraction
  `A →ₐ[R] D.constSubalgebra` sending `a` to `∑ i ∈ Finset.range q, (-x) ^ i * D i a`.
* `Algebra.TruncHigherDerivation.taylorProjectorEquivTrunc`: the `R`-algebra isomorphism
  `(Polynomial D.constSubalgebra) ⧸ Ideal.span {X ^ q} ≃ₐ[R] A` sending `X ↦ x`.

## Main results

* `Algebra.TruncHigherDerivation.taylorProjector_apply_of_mem`,
  `Algebra.TruncHigherDerivation.taylorProjector_self`,
  `Algebra.TruncHigherDerivation.eq_sum_taylorProjector_mul_pow`: retraction, coordinate
  vanishing, and explicit Taylor expansion in powers of `x`.
* `Algebra.TruncHigherDerivation.apply_eq_zero_of_mulVec_eq_zero`,
  `Algebra.TruncHigherDerivation.mem_constSubalgebra_of_mulVec_eq_zero`,
  `Algebra.TruncHigherDerivation.apply_eq_zero_of_sum_mul_eq_zero`,
  `Algebra.TruncHigherDerivation.mem_constSubalgebra_of_sum_mul_eq_zero`: Garcia–Voloch
  linear-relation Wronskian descent over arbitrary commutative rings.
* `Algebra.TruncHigherDerivation.exists_char_two_trunc_four_realization`,
  `Algebra.TruncHigherDerivation.exists_not_isIterative_counterexamples`: concrete
  characteristic-`2` realization and non-iterative characteristic-`3` sharpness witnesses.

## References

* A. Garcia and J. F. Voloch, *Wronskians and linear independence in fields of prime
  characteristic*, Manuscripta Math. **59** (1987), 457–469, doi:10.1007/bf01170848.
* H. Hasse and F. K. Schmidt, *Noch eine Begründung der Theorie der höheren
  Differentialquotienten in einem algebraischen Funktionenkörper einer Unbestimmten*, J. Reine
  Angew. Math. **177** (1937), 215–237, doi:10.1515/crll.1937.177.215.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762.
* S. Lang, *Algebra*, Graduate Texts in Mathematics, Springer-Verlag, New York, 2002,
  doi:10.1007/978-1-4613-0041-0.

## Tags

higher derivation, Hasse-Schmidt derivation, Taylor projector, Wronskian, Garcia-Voloch
-/

public section

open scoped Polynomial

namespace Algebra
namespace TruncHigherDerivation

/-! ### 1. Iterative Taylor Projector and Truncated Polynomial Decomposition -/

section TaylorProjector

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {q : ℕ}

private lemma taylorAlgHom_coord_eq (D : TruncHigherDerivation R A q) (hq : 0 < q)
    (hN : D.IsNormalized) (x : A) (hx1 : 1 < q → D 1 x = 1)
    (hxgt : ∀ i, 1 < i → i < q → D i x = 0) :
    D.taylorAlgHom x = Ideal.Quotient.mk _ (Polynomial.C x + Polynomial.X) := by
  rw [taylorAlgHom_def, Ideal.Quotient.eq, mem_span_X_pow_iff]; intro i hi
  rw [Polynomial.coeff_sub, coeff_sum_range_C_mul_X_pow _ hi, Polynomial.coeff_add]
  rcases i with _ | _ | i
  · simp [hN.apply_zero hq]
  · simp [hx1 hi]
  · rw [hxgt (i + 2) (by omega) hi, Polynomial.coeff_C_of_ne_zero (by omega),
      Polynomial.coeff_X_of_ne_one (by omega), add_zero, sub_self]

private lemma apply_neg_pow_coord (D : TruncHigherDerivation R A q) (hq : 0 < q)
    (hN : D.IsNormalized) (x : A) (hx1 : 1 < q → D 1 x = 1)
    (hxgt : ∀ i, 1 < i → i < q → D i x = 0) {r : ℕ} (hr : r < q) (i : ℕ) :
    D r ((-x) ^ i) =
      if r ≤ i then (-1 : A) ^ r * (i.choose r : A) * (-x) ^ (i - r) else 0 := by
  have hneg : -(Polynomial.C x + Polynomial.X : A[X]) =
      Polynomial.C (-x) + Polynomial.C (-1 : A) * Polynomial.X := by
    rw [Polynomial.C_neg, Polynomial.C_neg, Polynomial.C_1, neg_mul, one_mul, neg_add]
  have hhom : D.taylorAlgHom ((-x) ^ i) =
      Ideal.Quotient.mk _ ((Polynomial.C (-x) + Polynomial.C (-1 : A) * Polynomial.X) ^ i) := by
    rw [map_pow, map_neg, taylorAlgHom_coord_eq D hq hN x hx1 hxgt, ← map_neg, hneg, ← map_pow]
  have hc := congr_arg (truncPolyCoeff (R := R) q r) hhom
  rw [truncPolyCoeff_taylorAlgHom, truncPolyCoeff_mk, ite_eq_left hr,
    add_comm (Polynomial.C (-x)), Commute.add_pow (Commute.all _ _),
    Polynomial.finsetSum_coeff] at hc
  rw [hc]
  have hterm : ∀ k ∈ Finset.range (i + 1),
      ((Polynomial.C (-1 : A) * Polynomial.X) ^ k * Polynomial.C (-x) ^ (i - k) *
        (i.choose k : A[X])).coeff r =
        if k = r then (-1 : A) ^ k * (i.choose k : A) * (-x) ^ (i - k) else 0 := fun k _ ↦ by
    have hpoly : (Polynomial.C (-1 : A) * Polynomial.X) ^ k * Polynomial.C (-x) ^ (i - k) *
          (i.choose k : A[X]) =
        Polynomial.C ((-1 : A) ^ k * (i.choose k : A) * (-x) ^ (i - k)) * Polynomial.X ^ k := by
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        Polynomial.C_mul, Polynomial.C_mul]; ring
    rw [hpoly, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_congr rfl hterm]; by_cases hri : r ≤ i
  · rw [ite_eq_left hri, Finset.sum_eq_single r (fun _ _ hkr ↦ ite_eq_right hkr)
      (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm), ite_eq_left rfl]
  · rw [ite_eq_right hri]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega)

private lemma alternating_sum_choose_eq_zero {S : Type*} [CommRing S] {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range (m + 1), (-1 : S) ^ r * (m.choose r : S) = 0 := by
  have h := Commute.add_pow (Commute.all (-1 : S) 1) m
  rw [neg_add_cancel, zero_pow hm.ne'] at h; rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one]

private lemma choose_sub_add_mul_choose_sub {s m r : ℕ} (hms : m ≤ s) (hrm : r ≤ m) :
    (s - m + r).choose r * s.choose (m - r) = s.choose m * m.choose r := by
  have h := Nat.choose_mul (n := s) (k := m) (s := m - r) (Nat.sub_le m r)
  rw [Nat.choose_symm hrm, show s - (m - r) = s - m + r by omega,
    show m - (m - r) = r by omega] at h
  rw [mul_comm, h]

private noncomputable def evalTruncPoly {S : Type*} [CommRing S] [Algebra R S]
    (f : S →ₐ[R] A) (x : A) (hxq : x ^ q = 0) :
    (S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ q}) →ₐ[R] A :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : S[X]) ^ q})
    (Polynomial.aevalTower f x) fun _ hp ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [hxq]

private lemma evalTruncPoly_mk {S : Type*} [CommRing S] [Algebra R S]
    (f : S →ₐ[R] A) (x : A) (hxq : x ^ q = 0) (p : S[X]) :
    evalTruncPoly f x hxq (Ideal.Quotient.mk _ p) = Polynomial.aevalTower f x p := rfl

private noncomputable def taylorProjectorAmbient (D : TruncHigherDerivation R A q)
    (x : A) (hxq : x ^ q = 0) : A →ₐ[R] A :=
  (evalTruncPoly (AlgHom.id R A) (-x) (by rw [neg_pow, hxq, mul_zero])).comp D.taylorAlgHom

private lemma taylorProjectorAmbient_apply (D : TruncHigherDerivation R A q)
    (x : A) (hxq : x ^ q = 0) (a : A) :
    taylorProjectorAmbient D x hxq a = ∑ i ∈ Finset.range q, (-x) ^ i * D i a := by
  dsimp [taylorProjectorAmbient]; rw [taylorAlgHom_def, evalTruncPoly_mk, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, map_pow, Polynomial.aevalTower_C, Polynomial.aevalTower_X, AlgHom.id_apply,
      mul_comm]

private lemma taylorProjectorAmbient_mem_constSubalgebra (D : TruncHigherDerivation R A q)
    (hq : 0 < q) (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) (a : A) :
    taylorProjectorAmbient D x hxq a ∈ D.constSubalgebra := by
  rw [mem_constSubalgebra_iff, taylorProjectorAmbient_apply]; intro m hm0 hmq; rw [map_sum]
  -- Step 1: Expand each summand `D m ((-x) ^ i * D i a)` via Leibniz and iterativity.
  have hexp : ∀ i ∈ Finset.range q, D m ((-x) ^ i * D i a) = ∑ r ∈ Finset.range (m + 1),
      if r ≤ i ∧ m - r + i < q then (-1 : A) ^ r *
        ((i.choose r * (m - r + i).choose (m - r) : ℕ) : A) * (-x) ^ (i - r) * D (m - r + i) a
      else 0 := fun i _ ↦ by
    rw [D.apply_mul hmq]; refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    rw [apply_neg_pow_coord D hq hN x hx1 hxgt (by omega) i, hI.apply_apply_eq,
      ← Nat.cast_smul_eq_nsmul A, Algebra.smul_def, map_natCast]
    by_cases hri : r ≤ i
    · by_cases hs : m - r + i < q
      · rw [ite_eq_left hri, ite_eq_left ⟨hri, hs⟩, Nat.cast_mul]; ring
      · rw [ite_eq_left hri, ite_eq_right (fun h ↦ hs h.2), D.apply_eq_zero_of_le (not_lt.mp hs),
          mul_zero, mul_zero]
    · rw [ite_eq_right hri, ite_eq_right (fun h ↦ hri h.1), zero_mul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  -- Step 2: Reindex `i ↦ s = m - r + i` in `Finset.Ico m q` and regroup binomial coefficients.
  have hreindex : ∀ r ∈ Finset.range (m + 1),
      (∑ i ∈ Finset.range q, if r ≤ i ∧ m - r + i < q then (-1 : A) ^ r *
          ((i.choose r * (m - r + i).choose (m - r) : ℕ) : A) * (-x) ^ (i - r) * D (m - r + i) a
        else 0) = ∑ s ∈ Finset.Ico m q,
          (-1 : A) ^ r * (s.choose m : A) * (m.choose r : A) * (-x) ^ (s - m) * D s a := by
    intro r hr; rw [Finset.mem_range] at hr; rw [← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun s _ ↦ s - m + r)
      (fun s hs ↦ by
        rw [Finset.mem_Ico] at hs; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Ico] at hs₁ hs₂; omega)
      (fun i hi ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hi
        exact ⟨m - r + i, Finset.mem_Ico.mpr ⟨by omega, hi.2.2⟩, by omega⟩)
      (fun s hs ↦ by
        rw [Finset.mem_Ico] at hs
        rw [show m - r + (s - m + r) = s by omega, show s - m + r - r = s - m by omega,
          choose_sub_add_mul_choose_sub hs.1 (by omega), Nat.cast_mul]; ring)
  -- Step 3: Cancel each `s`-fiber by the alternating binomial sum `(1 - 1) ^ m = 0`.
  rw [Finset.sum_congr rfl hreindex, Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hfactor : ∑ r ∈ Finset.range (m + 1),
      (-1 : A) ^ r * (s.choose m : A) * (m.choose r : A) * (-x) ^ (s - m) * D s a =
      (∑ r ∈ Finset.range (m + 1), (-1 : A) ^ r * (m.choose r : A)) *
        ((s.choose m : A) * (-x) ^ (s - m) * D s a) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor, alternating_sum_choose_eq_zero hm0, zero_mul]

/-- The iterative Taylor retraction `A →ₐ[R] D.constSubalgebra` sending `a` to
`∑ i ∈ Finset.range q, (-x) ^ i * D i a`. -/
noncomputable def taylorProjector (D : TruncHigherDerivation R A q) (hq : 0 < q)
    (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) :
    A →ₐ[R] D.constSubalgebra :=
  (taylorProjectorAmbient D x hxq).codRestrict D.constSubalgebra
    (taylorProjectorAmbient_mem_constSubalgebra D hq hN hI x hxq hx1 hxgt)

/-- Explicit formula for `taylorProjector` coerced into `A`. -/
@[simp, grind =] theorem coe_taylorProjector_apply (D : TruncHigherDerivation R A q) (hq : 0 < q)
    (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) (a : A) :
    (D.taylorProjector hq hN hI x hxq hx1 hxgt a : A) =
      ∑ i ∈ Finset.range q, (-x) ^ i * D i a := taylorProjectorAmbient_apply D x hxq a

/-- `taylorProjector` fixes every element of `D.constSubalgebra`. -/
theorem taylorProjector_apply_of_mem (D : TruncHigherDerivation R A q) (hq : 0 < q)
    (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0)
    {c : A} (hc : c ∈ D.constSubalgebra) :
    D.taylorProjector hq hN hI x hxq hx1 hxgt c = ⟨c, hc⟩ := by
  ext; rw [coe_taylorProjector_apply]; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range m, (-x) ^ (k + 1) * D (k + 1) c = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hc (k + 1) (Nat.succ_pos k) (by have := Finset.mem_range.mp hk; omega), mul_zero]
  rw [htail, zero_add, pow_zero, one_mul, hN.apply_zero hq]

/-- `taylorProjector` restricts to the identity on `D.constSubalgebra`. -/
@[simp, grind =] theorem taylorProjector_coe (D : TruncHigherDerivation R A q) (hq : 0 < q)
    (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) (c : D.constSubalgebra) :
    D.taylorProjector hq hN hI x hxq hx1 hxgt (c : A) = c :=
  taylorProjector_apply_of_mem D hq hN hI x hxq hx1 hxgt c.2

/-- `taylorProjector` annihilates the differential coordinate `x`. -/
@[simp, grind =] theorem taylorProjector_self (D : TruncHigherDerivation R A q) (hq : 0 < q)
    (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) :
    D.taylorProjector hq hN hI x hxq hx1 hxgt x = 0 := by
  ext; change taylorProjectorAmbient D x hxq x = 0; dsimp [taylorProjectorAmbient]
  rw [taylorAlgHom_coord_eq D hq hN x hx1 hxgt, evalTruncPoly_mk, map_add,
    Polynomial.aevalTower_C, Polynomial.aevalTower_X, AlgHom.id_apply, add_neg_cancel]

/-- Explicit Taylor expansion of any `a : A` in powers of `x` with coefficients in
`D.constSubalgebra`. -/
theorem eq_sum_taylorProjector_mul_pow (D : TruncHigherDerivation R A q) (hq : 0 < q)
    (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) (a : A) :
    a = ∑ j ∈ Finset.range q, (D.taylorProjector hq hN hI x hxq hx1 hxgt (D j a) : A) * x ^ j := by
  -- Step 1: Expand each summand `π_x (D j a) * x ^ j` via iterativity.
  have hterm : ∀ j ∈ Finset.range q,
      (D.taylorProjector hq hN hI x hxq hx1 hxgt (D j a) : A) * x ^ j = ∑ i ∈ Finset.range q,
        if i + j < q then (-1 : A) ^ i * ((i + j).choose i : A) * x ^ (i + j) * D (i + j) a
        else 0 := fun j _ ↦ by
    rw [coe_taylorProjector_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hI.apply_apply_eq]; split_ifs with hij
    · rw [← Nat.cast_smul_eq_nsmul A, Algebra.smul_def, map_natCast, neg_pow, pow_add]; ring
    · rw [D.apply_eq_zero_of_le (not_lt.mp hij), smul_zero, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  -- Step 2: Reindex the double sum by total degree `s = i + j < q`.
  have hdouble : (∑ j ∈ Finset.range q, ∑ i ∈ Finset.range q, if i + j < q then
          (-1 : A) ^ i * ((i + j).choose i : A) * x ^ (i + j) * D (i + j) a else 0) =
      ∑ s ∈ Finset.range q, ∑ i ∈ Finset.range (s + 1),
        (-1 : A) ^ i * (s.choose i : A) * x ^ s * D s a := by
    rw [← Finset.sum_product']; simp only [← Finset.sum_filter]
    have hsigma : (∑ s ∈ Finset.range q, ∑ i ∈ Finset.range (s + 1),
          (-1 : A) ^ i * (s.choose i : A) * x ^ s * D s a) =
        ∑ p ∈ (Finset.range q).sigma Finset.antidiagonal,
          (-1 : A) ^ p.2.1 * (p.1.choose p.2.1 : A) * x ^ p.1 * D p.1 a := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i _ ↦ (-1 : A) ^ i * (s.choose i : A) * x ^ s * D s a) s).symm
    rw [hsigma]; symm
    refine Finset.sum_bij (fun (p : (_ : ℕ) × ℕ × ℕ) _ ↦ (p.2.2, p.2.1))
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rcases p₁ with ⟨s₁, i₁, j₁⟩; rcases p₂ with ⟨s₂, i₂, j₂⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Prod.mk.injEq] at hp₁ hp₂ h
        rcases h with ⟨rfl, rfl⟩
        have hs : s₁ = s₂ := hp₁.2.symm.trans hp₂.2
        subst hs; rfl)
      (fun ji hji ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
        exact ⟨⟨ji.2 + ji.1, (ji.2, ji.1)⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hji.2, Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hp; rw [hp.2])
  -- Step 3: Cancel all terms with `s > 0`, leaving only `s = 0` (`D 0 a = a`).
  rw [hdouble]; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'; rw [Finset.sum_range_succ']
  have hpos : ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range (k + 1 + 1),
      (-1 : A) ^ i * ((k + 1).choose i : A) * x ^ (k + 1) * D (k + 1) a = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hf : ∑ i ∈ Finset.range (k + 1 + 1),
          (-1 : A) ^ i * ((k + 1).choose i : A) * x ^ (k + 1) * D (k + 1) a =
          (∑ i ∈ Finset.range (k + 1 + 1), (-1 : A) ^ i * ((k + 1).choose i : A)) *
            (x ^ (k + 1) * D (k + 1) a) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hf, alternating_sum_choose_eq_zero (Nat.succ_pos k), zero_mul]
  rw [hpos, zero_add, Finset.sum_range_one]; simp [hN.apply_zero hq]

/-- `R`-algebra isomorphism `(Polynomial D.constSubalgebra) ⧸ Ideal.span {X ^ q} ≃ₐ[R] A` sending
`X ↦ x`, induced by `taylorProjector`. -/
noncomputable def taylorProjectorEquivTrunc (D : TruncHigherDerivation R A q)
    (hq : 0 < q) (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) :
    (Polynomial D.constSubalgebra ⧸
      Ideal.span {(Polynomial.X : Polynomial D.constSubalgebra) ^ q}) ≃ₐ[R] A :=
  let π := D.taylorProjector hq hN hI x hxq hx1 hxgt
  let fwd := evalTruncPoly D.constSubalgebra.val x hxq
  let bwd := (mapTruncPoly π q).comp D.taylorAlgHom
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun a ↦ by
      dsimp [fwd, bwd]; rw [taylorAlgHom_def, mapTruncPoly_mk, evalTruncPoly_mk]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_pow,
        Polynomial.aevalTower_C, Polynomial.aevalTower_X, Subalgebra.coe_val]
      exact (eq_sum_taylorProjector_mul_pow D hq hN hI x hxq hx1 hxgt a).symm)
    (by
      apply AlgHom.toRingHom_injective; apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext
      · intro c
        change bwd (fwd (Ideal.Quotient.mk _ (Polynomial.C c))) =
          Ideal.Quotient.mk _ (Polynomial.C c)
        have htaylor_c : D.taylorAlgHom (c : A) = Ideal.Quotient.mk _ (Polynomial.C (c : A)) := by
          rw [taylorAlgHom_def, Ideal.Quotient.eq, mem_span_X_pow_iff]; intro i hi
          rw [Polynomial.coeff_sub, coeff_sum_range_C_mul_X_pow _ hi]
          rcases eq_or_ne i 0 with rfl | hi0
          · simp [hN.apply_zero hq]
          · rw [c.2 i (Nat.pos_of_ne_zero hi0) hi, Polynomial.coeff_C_of_ne_zero hi0, sub_self]
        rw [show fwd (Ideal.Quotient.mk _ (Polynomial.C c)) = (c : A) by
          simp [fwd, evalTruncPoly_mk, Polynomial.aevalTower_C]]
        dsimp [bwd]; rw [htaylor_c, mapTruncPoly_mk, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, taylorProjector_coe]
      · change bwd (fwd (Ideal.Quotient.mk _ Polynomial.X)) = Ideal.Quotient.mk _ Polynomial.X
        rw [show fwd (Ideal.Quotient.mk _ Polynomial.X) = x by
          simp [fwd, evalTruncPoly_mk, Polynomial.aevalTower_X]]
        dsimp [bwd]; rw [taylorAlgHom_coord_eq D hq hN x hx1 hxgt, mapTruncPoly_mk,
          Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, taylorProjector_self, map_zero, zero_add])

/-- Evaluation of `taylorProjectorEquivTrunc` on the generator `X` is `x`. -/
@[simp, grind =] theorem taylorProjectorEquivTrunc_mk_X (D : TruncHigherDerivation R A q)
    (hq : 0 < q) (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) :
    D.taylorProjectorEquivTrunc hq hN hI x hxq hx1 hxgt (Ideal.Quotient.mk _ Polynomial.X) = x := by
  change evalTruncPoly D.constSubalgebra.val x hxq (Ideal.Quotient.mk _ Polynomial.X) = x
  simp [evalTruncPoly_mk, Polynomial.aevalTower_X]

/-- Evaluation of `taylorProjectorEquivTrunc` on a constant `C c` is `(c : A)`. -/
@[simp, grind =] theorem taylorProjectorEquivTrunc_mk_C (D : TruncHigherDerivation R A q)
    (hq : 0 < q) (hN : D.IsNormalized) (hI : D.IsIterative) (x : A) (hxq : x ^ q = 0)
    (hx1 : 1 < q → D 1 x = 1) (hxgt : ∀ i, 1 < i → i < q → D i x = 0) (c : D.constSubalgebra) :
    D.taylorProjectorEquivTrunc hq hN hI x hxq hx1 hxgt
      (Ideal.Quotient.mk _ (Polynomial.C c)) = (c : A) := by
  change evalTruncPoly D.constSubalgebra.val x hxq (Ideal.Quotient.mk _ (Polynomial.C c)) = (c : A)
  simp [evalTruncPoly_mk, Polynomial.aevalTower_C]

end TaylorProjector

/-! ### 2. Garcia–Voloch Wronskian Descent over Arbitrary Commutative Rings -/

section GarciaVoloch

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {q : ℕ}

/-- **Garcia–Voloch Wronskian Descent** over arbitrary commutative rings: if `D` is a normalized,
iterative truncated higher derivation of order `< q` on `A`, `∑ c, u c * D i (φ c) = D i ψ` holds
for all `i < q`, and some square submatrix `(D (ρ r) (φ c))` (`ρ r < q`) has unit determinant in
`A`, then `D k (u c) = 0` for all `k > 0` and all `c`. -/
theorem apply_eq_zero_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : TruncHigherDerivation R A q} (hN : D.IsNormalized) (hI : D.IsIterative)
    {φ u : ι → A} {ψ : A} (hrel : ∀ i < q, ∑ c : ι, u c * D i (φ c) = D i ψ)
    {ρ : ι → ℕ} (hρ : ∀ r, ρ r < q)
    (hdet : IsUnit (Matrix.of fun r c : ι ↦ D (ρ r) (φ c)).det)
    {k : ℕ} (hk : 0 < k) (c : ι) : D k (u c) = 0 := by
  by_cases hkq : k < q
  · induction k using Nat.strong_induction_on generalizing c with
    | ind k ih =>
      have hq : 0 < q := by omega
      -- Step 1: Differentiate the relation by `D k` and cancel lower-order terms via IH.
      have hlin_zero : ∀ i < q, ∑ c' : ι, D k (u c') * D i (φ c') = 0 := by
        intro i hi; have hact := congr_arg (D k) (hrel i hi)
        rw [map_sum, hI.apply_apply_eq] at hact
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have hexp : ∀ c' : ι, D (m + 1) (u c' * D i (φ c')) =
            D (m + 1) (u c') * D i (φ c') +
              (m + 1 + i).choose (m + 1) • (u c' * D (m + 1 + i) (φ c')) := fun c' ↦ by
          rw [D.apply_mul hkq, Finset.sum_range_succ, Finset.sum_range_succ']
          have hmid : ∑ r ∈ Finset.range m,
              D (r + 1) (u c') * D (m + 1 - (r + 1)) (D i (φ c')) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by
              rw [ih (r + 1) (by have := Finset.mem_range.mp hr; omega) (Nat.succ_pos r) c'
                (by have := Finset.mem_range.mp hr; omega), zero_mul]
          rw [hmid, zero_add, Nat.sub_self, Nat.sub_zero, hN.apply_zero hq, hN.apply_zero hq,
            hI.apply_apply_eq, mul_smul_comm, add_comm]
        simp only [hexp] at hact; rw [Finset.sum_add_distrib, ← Finset.smul_sum] at hact
        have hshift : (m + 1 + i).choose (m + 1) • ∑ c' : ι, u c' * D (m + 1 + i) (φ c') =
            (m + 1 + i).choose (m + 1) • D (m + 1 + i) ψ := by
          by_cases hsum : m + 1 + i < q
          · rw [hrel (m + 1 + i) hsum]
          · simp [D.apply_eq_zero_of_le (not_lt.mp hsum)]
        rw [hshift] at hact; exact add_right_cancel (hact.trans (zero_add _).symm)
      -- Step 2: Multiply `M * (D k ∘ u) = 0` on the left by `M.adjugate` and cancel `det M`.
      let M : Matrix ι ι A := Matrix.of fun r c' ↦ D (ρ r) (φ c')
      have hMw : M.mulVec (fun c' ↦ D k (u c')) = 0 := by
        ext r; simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
        simpa [mul_comm] using hlin_zero (ρ r) (hρ r)
      have hadj : (M.adjugate * M).mulVec (fun c' ↦ D k (u c')) = 0 := by
        rw [← Matrix.mulVec_mulVec, hMw, Matrix.mulVec_zero]
      rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
      exact hdet.mul_right_eq_zero.mp (by simpa [smul_eq_mul] using congr_fun hadj c)
  · exact D.apply_eq_zero_of_le (not_lt.mp hkq) (u c)

/-- Under the hypotheses of `apply_eq_zero_of_mulVec_eq_zero`, every coefficient `u c` lies in
`D.constSubalgebra`. -/
theorem mem_constSubalgebra_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : TruncHigherDerivation R A q} (hN : D.IsNormalized) (hI : D.IsIterative)
    {φ u : ι → A} {ψ : A} (hrel : ∀ i < q, ∑ c : ι, u c * D i (φ c) = D i ψ)
    {ρ : ι → ℕ} (hρ : ∀ r, ρ r < q)
    (hdet : IsUnit (Matrix.of fun r c : ι ↦ D (ρ r) (φ c)).det) (c : ι) :
    u c ∈ D.constSubalgebra :=
  fun _ hk0 _ ↦ apply_eq_zero_of_mulVec_eq_zero hN hI hrel hρ hdet hk0 c

/-- Homogeneous `(m + 1)`-column Garcia–Voloch corollary: if `∑ c, u c * D i (φ c) = 0` for all
`i < q`, `u j₀ ∈ D.constSubalgebra`, and the `m × m` submatrix deleting column `j₀` along rows
`ρ r < q` has unit determinant, then `D k (u c) = 0` for all `k > 0` and all `c`. -/
theorem apply_eq_zero_of_sum_mul_eq_zero {m : ℕ} {D : TruncHigherDerivation R A q}
    (hN : D.IsNormalized) (hI : D.IsIterative) {φ u : Fin (m + 1) → A}
    (hrel : ∀ i < q, ∑ c : Fin (m + 1), u c * D i (φ c) = 0)
    (j₀ : Fin (m + 1)) (hj₀ : u j₀ ∈ D.constSubalgebra)
    {ρ : Fin m → ℕ} (hρ : ∀ r, ρ r < q)
    (hdet : IsUnit (Matrix.of fun r c : Fin m ↦ D (ρ r) (φ (j₀.succAbove c))).det)
    {k : ℕ} (hk : 0 < k) (c : Fin (m + 1)) : D k (u c) = 0 := by
  by_cases hc : c = j₀
  · subst hc; exact (mem_constSubalgebra_iff_forall_pos D).mp hj₀ k hk
  · obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
    have hrel' : ∀ i < q,
        ∑ d : Fin m, u (j₀.succAbove d) * D i (φ (j₀.succAbove d)) =
          D i (-(u j₀ * φ j₀)) := fun i hi ↦ by
      have hsplit := hrel i hi; rw [Fin.sum_univ_succAbove _ j₀] at hsplit
      rw [map_neg, hN.apply_mul_of_mem_constSubalgebra hj₀]; linear_combination hsplit
    exact apply_eq_zero_of_mulVec_eq_zero hN hI hrel' hρ hdet hk c'

/-- Under the hypotheses of `apply_eq_zero_of_sum_mul_eq_zero`, every coefficient `u c` lies in
`D.constSubalgebra`. -/
theorem mem_constSubalgebra_of_sum_mul_eq_zero {m : ℕ} {D : TruncHigherDerivation R A q}
    (hN : D.IsNormalized) (hI : D.IsIterative) {φ u : Fin (m + 1) → A}
    (hrel : ∀ i < q, ∑ c : Fin (m + 1), u c * D i (φ c) = 0)
    (j₀ : Fin (m + 1)) (hj₀ : u j₀ ∈ D.constSubalgebra)
    {ρ : Fin m → ℕ} (hρ : ∀ r, ρ r < q)
    (hdet : IsUnit (Matrix.of fun r c : Fin m ↦ D (ρ r) (φ (j₀.succAbove c))).det)
    (c : Fin (m + 1)) : u c ∈ D.constSubalgebra :=
  fun _ hk0 _ ↦ apply_eq_zero_of_sum_mul_eq_zero hN hI hrel j₀ hj₀ hρ hdet hk0 c

end GarciaVoloch

/-! ### 3. Concrete Characteristic-2 Realization and Non-Iterative Sharpness Witnesses -/

section Witnesses

private lemma quotient_mk_ne_zero_of_coeff {S : Type*} [CommRing S] {q k : ℕ}
    (hk : k < q) {p : S[X]} (hp : p.coeff k ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : S[X]) ^ q}) p ≠ 0 := fun h0 ↦ by
  have hc := congr_arg (truncPolyCoeff (R := S) q k) h0
  rw [truncPolyCoeff_mk, ite_eq_left hk, LinearMap.map_zero] at hc
  exact hp hc

/-- Concrete characteristic-`2` realization on `A = (ZMod 2)[X] ⧸ Ideal.span {X ^ 4}` (`q = 4`):
truncating `Polynomial.hasseHigherDerivation (ZMod 2)` and descending to `A` produces a normalized,
iterative truncated higher derivation `D` of order `< 4` for which `x = mk X` satisfies
`x ^ 4 = 0`, `x ^ 2 ≠ 0`, `D 1 x = 1`, `D 2 x = 0`, `D 3 x = 0`, `D 2 (x ^ 2) = 1 ≠ 0`, and
`(Polynomial D.constSubalgebra) ⧸ (X ^ 4) ≃ₐ[ZMod 2] A`. -/
theorem exists_char_two_trunc_four_realization :
    let I : Ideal (ZMod 2)[X] := Ideal.span {(Polynomial.X : (ZMod 2)[X]) ^ 4}
    let x : (ZMod 2)[X] ⧸ I := Ideal.Quotient.mk I Polynomial.X
    ∃ D : TruncHigherDerivation (ZMod 2) ((ZMod 2)[X] ⧸ I) 4,
      D.IsNormalized ∧ D.IsIterative ∧ x ^ 4 = 0 ∧ x ^ 2 ≠ 0 ∧
      D 1 x = 1 ∧ D 2 x = 0 ∧ D 3 x = 0 ∧ D 2 (x ^ 2) = 1 ∧ (1 : (ZMod 2)[X] ⧸ I) ≠ 0 ∧
      Nonempty ((Polynomial D.constSubalgebra ⧸
        Ideal.span {(Polynomial.X : Polynomial D.constSubalgebra) ^ 4}) ≃ₐ[ZMod 2]
        ((ZMod 2)[X] ⧸ I)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro I x
  let D₀ := (Polynomial.hasseHigherDerivation (ZMod 2)).toTrunc (2 ^ 2)
  have hN₀ : D₀.IsNormalized := (Polynomial.isNormalized_hasseHigherDerivation _).toTrunc _
  have hI₀ : D₀.IsIterative := (Polynomial.isIterative_hasseHigherDerivation _).toTrunc_prime_pow 2
  have hstab : ∀ i < 2 ^ 2, ∀ f ∈ I, D₀ i f ∈ I :=
    fun _ hi _ hf ↦ hN₀.mem_span_pow_char_pow Polynomial.X hi hf
  let D : TruncHigherDerivation (ZMod 2) ((ZMod 2)[X] ⧸ I) 4 := D₀.quotient I hstab
  have hN : D.IsNormalized := hN₀.quotient I hstab
  have hIt : D.IsIterative := hI₀.quotient I hstab
  have hx4 : x ^ 4 = 0 := by
    dsimp [x, I]; rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hx2_ne : x ^ 2 ≠ 0 := by
    dsimp [x, I]; rw [← map_pow]
    exact quotient_mk_ne_zero_of_coeff (by omega : 2 < 4)
      (by rw [Polynomial.coeff_X_pow_self]; exact one_ne_zero)
  have h1_ne : (1 : (ZMod 2)[X] ⧸ I) ≠ 0 := by
    change Ideal.Quotient.mk I 1 ≠ 0
    exact quotient_mk_ne_zero_of_coeff (by omega : 0 < 4)
      (by rw [AddMonoidAlgebra.coeff_one_zero]; exact one_ne_zero)
  have hD1x : D 1 x = 1 := by
    dsimp [D, x, D₀]; rw [quotient_mk, HigherDerivation.toTrunc_apply_of_lt _ (by omega),
      Polynomial.hasseHigherDerivation_apply, Polynomial.hasseDeriv_one', Polynomial.derivative_X,
      map_one]
  have hDkx : ∀ k, 1 < k → k < 4 → D k x = 0 := fun k hk1 hk4 ↦ by
    dsimp [D, x, D₀]; rw [quotient_mk, HigherDerivation.toTrunc_apply_of_lt _ hk4,
      Polynomial.hasseHigherDerivation_apply, @Polynomial.hasseDeriv_X (ZMod 2) _ k hk1, map_zero]
  have hD2x2 : D 2 (x ^ 2) = 1 := by
    dsimp [D, x, D₀]; rw [← map_pow, quotient_mk, HigherDerivation.toTrunc_apply_of_lt _ (by omega),
      Polynomial.hasseHigherDerivation_apply]
    have hh : Polynomial.hasseDeriv 2 ((Polynomial.X : (ZMod 2)[X]) ^ 2) = 1 := by
      ext n; rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
    rw [hh, map_one]
  exact ⟨D, hN, hIt, hx4, hx2_ne, hD1x, hDkx 2 (by omega) (by omega),
    hDkx 3 (by omega) (by omega), hD2x2, h1_ne,
    ⟨D.taylorProjectorEquivTrunc (by omega) hN hIt x hx4 (fun _ ↦ hD1x) hDkx⟩⟩

private theorem exists_not_isIterative_counterexamples_aux
    (B₀ B : Type) [CommRing B₀] [CommRing B] [Algebra (ZMod 3) B₀] [Algebra (ZMod 3) B]
    (e₀ : ((ZMod 3)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod 3)[X]) ^ 3}) ≃ₐ[ZMod 3] B₀)
    (eB : (B₀[X] ⧸ Ideal.span {(Polynomial.X : B₀[X]) ^ 3}) ≃ₐ[ZMod 3] B) :
    ∃ (D : TruncHigherDerivation (ZMod 3) B 3) (z w : B),
      D.IsNormalized ∧ ¬ D.IsIterative ∧
      z ^ 3 = 0 ∧ D 1 z = 1 ∧ (∀ i, 1 < i → i < 3 → D i z = 0) ∧
      (∑ i ∈ Finset.range 3, (-z) ^ i * D i w) ∉ D.constSubalgebra ∧
      IsUnit (Matrix.of fun (_ _ : Fin 1) ↦ D 1 z).det ∧
      (∀ i < 3, ∑ _c : Fin 1, w * D i z = D i (w * z)) ∧ D 2 w ≠ 0 := by
  let Q := B[X] ⧸ Ideal.span {(Polynomial.X : B[X]) ^ 3}
  let z₀ : B₀ := e₀ (Ideal.Quotient.mk _ Polynomial.X)
  let z : B := eB (Ideal.Quotient.mk _ (Polynomial.C z₀))
  let w : B := eB (Ideal.Quotient.mk _ Polynomial.X)
  -- Step 1: Verify `z ≠ 0`, `z ^ 3 = 0`, and `w ^ 3 = 0`.
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦
    quotient_mk_ne_zero_of_coeff (by omega : 1 < 3)
      (by rw [Polynomial.coeff_X_one]; exact one_ne_zero)
      (e₀.injective (by simpa [z₀] using h0))
  have hz_ne : z ≠ 0 := fun h0 ↦
    quotient_mk_ne_zero_of_coeff (by omega : 0 < 3)
      (by rw [Polynomial.coeff_C_zero]; exact hz₀_ne)
      (eB.injective (by simpa [z] using h0))
  have hz3 : z ^ 3 = 0 := by
    have hz₀3 : z₀ ^ 3 = 0 := by
      dsimp [z₀]; rw [← map_pow, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    dsimp [z]; rw [← map_pow, ← map_pow, ← Polynomial.C_pow, hz₀3, map_zero, map_zero, map_zero]
  have hw3 : w ^ 3 = 0 := by
    dsimp [w]; rw [← map_pow, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
  -- Step 2: Construct `Φ : B →ₐ[ZMod 3] B[X] / (X ^ 3)` and the associated `D`.
  let yQ : Q := Ideal.Quotient.mk _ Polynomial.X
  let cQ : B →ₐ[ZMod 3] Q := (Ideal.Quotient.mkₐ (ZMod 3)
    (Ideal.span {(Polynomial.X : B[X]) ^ 3})).comp (IsScalarTower.toAlgHom (ZMod 3) B B[X])
  have hcQ : ∀ b : B, cQ b = Ideal.Quotient.mk _ (Polynomial.C b) := fun _ ↦ rfl
  have hyQ3 : yQ ^ 3 = 0 := by
    dsimp [yQ]; rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hpQ : ((3 : ℕ) : Q) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 3) Q), CharP.cast_eq_zero (ZMod 3) 3, map_zero]
  have hcuber : ∀ u v : Q, (u + v) ^ 3 = u ^ 3 + v ^ 3 :=
    fun u v ↦ add_pow_prime_pow_of_natCast_eq_zero Nat.prime_three hpQ u v 1
  let lift₀ := Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : (ZMod 3)[X]) ^ 3})
    (Polynomial.aeval (R := ZMod 3) (cQ z + yQ)) fun _ hf ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
      simp only [map_mul, map_pow, Polynomial.aeval_X]
      rw [hcuber, ← map_pow, hz3, map_zero, hyQ3, add_zero, zero_mul]
  let φB₀ : B₀ →ₐ[ZMod 3] Q := lift₀.comp e₀.symm.toAlgHom
  let targetW : Q := cQ w + (-(cQ (z ^ 2)) * yQ + cQ z * yQ ^ 2)
  have htargetW3 : targetW ^ 3 = 0 := by
    dsimp [targetW]; rw [hcuber, hcuber, ← map_pow, hw3, map_zero, mul_pow, mul_pow, ← pow_mul,
      show yQ ^ (2 * 3) = (yQ ^ 3) ^ 2 by ring, hyQ3, zero_pow (by omega), mul_zero, mul_zero,
      add_zero, add_zero]
  let liftB := Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : B₀[X]) ^ 3})
    (Polynomial.aevalTower φB₀ targetW) fun _ hf ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf; simp [htargetW3]
  let Φ : B →ₐ[ZMod 3] Q := liftB.comp eB.symm.toAlgHom
  have hΦ_z : Φ z = Ideal.Quotient.mk _ (Polynomial.C z + Polynomial.X) := by
    change liftB (eB.symm (eB (Ideal.Quotient.mk _ (Polynomial.C z₀)))) = _
    rw [eB.symm_apply_apply]; change Polynomial.aevalTower φB₀ targetW (Polynomial.C z₀) = _
    rw [Polynomial.aevalTower_C]; change lift₀ (e₀.symm (e₀ (Ideal.Quotient.mk _ Polynomial.X))) = _
    rw [e₀.symm_apply_apply]; change Polynomial.aeval (cQ z + yQ) Polynomial.X = _
    rw [Polynomial.aeval_X, hcQ]; dsimp [yQ]; rw [map_add]
  have hΦ_w : Φ w = Ideal.Quotient.mk _ (Polynomial.C w -
      Polynomial.C (z ^ 2) * Polynomial.X + Polynomial.C z * Polynomial.X ^ 2) := by
    change liftB (eB.symm (eB (Ideal.Quotient.mk _ Polynomial.X))) = _
    rw [eB.symm_apply_apply]; change Polynomial.aevalTower φB₀ targetW Polynomial.X = _
    rw [Polynomial.aevalTower_X]; dsimp [targetW, yQ]
    rw [hcQ, hcQ, hcQ, Polynomial.C_pow, map_add, map_sub, map_mul, map_mul, map_pow, map_pow]; ring
  let D : TruncHigherDerivation (ZMod 3) B 3 := ofTruncPolyAlgHom Φ
  have hD_z : D 0 z = z ∧ D 1 z = 1 ∧ D 2 z = 0 := by
    refine ⟨by simp [D, hΦ_z], by simp [D, hΦ_z], ?_⟩
    rw [show D 2 z = truncPolyCoeff (R := ZMod 3) 3 2 (Φ z) from ofTruncPolyAlgHom_apply Φ 2 z,
      hΦ_z, truncPolyCoeff_mk, ite_eq_left (by omega), Polynomial.coeff_add,
      Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_X_of_ne_one (by omega), add_zero]
  have hD_w0 : D 0 w = w := by
    rw [show D 0 w = truncPolyCoeff (R := ZMod 3) 3 0 (Φ w) from ofTruncPolyAlgHom_apply Φ 0 w,
      hΦ_w, truncPolyCoeff_mk, ite_eq_left (by omega), Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X, ite_eq_right (by omega),
      Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega), sub_zero, add_zero]
  have hD_w1 : D 1 w = -(z ^ 2) := by
    rw [show D 1 w = truncPolyCoeff (R := ZMod 3) 3 1 (Φ w) from ofTruncPolyAlgHom_apply Φ 1 w,
      hΦ_w, truncPolyCoeff_mk, ite_eq_left (by omega), Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_C_mul_X, ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega), zero_sub, add_zero]
  have hD_w2 : D 2 w = z := by
    rw [show D 2 w = truncPolyCoeff (R := ZMod 3) 3 2 (Φ w) from ofTruncPolyAlgHom_apply Φ 2 w,
      hΦ_w, truncPolyCoeff_mk, ite_eq_left (by omega), Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_C_mul_X, ite_eq_right (by omega),
      Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, sub_zero, zero_add]
  -- Step 3: Prove `D` is normalized by checking `truncPolyEvalZero ∘ Φ = id` on generators.
  have hN : D.IsNormalized := by
    rw [isNormalized_ofTruncPolyAlgHom_iff]; intro hq3
    let lhsHom : B →+* B := (truncPolyEvalZero hq3).comp Φ.toRingHom
    have hB₀_eq : (lhsHom.comp (eB.toRingHom.comp
        ((Ideal.Quotient.mk _).comp Polynomial.C))).comp
          (e₀.toRingHom.comp (Ideal.Quotient.mk _)) =
        (eB.toRingHom.comp ((Ideal.Quotient.mk _).comp Polynomial.C)).comp
          (e₀.toRingHom.comp (Ideal.Quotient.mk _)) := by
      apply Polynomial.ringHom_ext
      · intro c; have hc₀ := e₀.commutes c; have hcB := eB.commutes c
        change lhsHom (eB (Ideal.Quotient.mk _ (Polynomial.C (e₀ (Ideal.Quotient.mk _
          (Polynomial.C c)))))) = eB (Ideal.Quotient.mk _ (Polynomial.C (e₀ (Ideal.Quotient.mk _
          (Polynomial.C c)))))
        rw [show e₀ (Ideal.Quotient.mk _ (Polynomial.C c)) = algebraMap (ZMod 3) B₀ c from hc₀,
          show eB (Ideal.Quotient.mk _ (Polynomial.C (algebraMap (ZMod 3) B₀ c))) =
            algebraMap (ZMod 3) B c from hcB]
        dsimp [lhsHom]; rw [AlgHom.commutes]
        exact (truncPolyEvalZero_mk hq3 _).trans Polynomial.coeff_C_zero
      · change truncPolyEvalZero hq3 (Φ z) = z
        rw [truncPolyEvalZero_eq_truncPolyCoeff (R := ZMod 3) hq3, ← ofTruncPolyAlgHom_apply Φ 0 z]
        exact hD_z.1
    have hring_id : lhsHom.comp eB.toRingHom = eB.toRingHom := by
      apply Ideal.Quotient.ringHom_ext; apply Polynomial.ringHom_ext
      · intro b₀; obtain ⟨p₀, hp₀⟩ := Ideal.Quotient.mk_surjective (e₀.symm b₀)
        rw [show b₀ = e₀ (Ideal.Quotient.mk _ p₀) by simpa using (congr_arg e₀ hp₀).symm]
        exact RingHom.congr_fun hB₀_eq p₀
      · change truncPolyEvalZero hq3 (Φ w) = w
        rw [truncPolyEvalZero_eq_truncPolyCoeff (R := ZMod 3) hq3, ← ofTruncPolyAlgHom_apply Φ 0 w]
        exact hD_w0
    intro b; rw [← truncPolyEvalZero_eq_truncPolyCoeff (R := ZMod 3) hq3]
    simpa [lhsHom] using RingHom.congr_fun hring_id (eB.symm b)
  -- Step 4: Witness failure of iterativity and non-constancy of the Taylor projector expression.
  have hnotIt : ¬ D.IsIterative := fun hIt ↦ by
    have h11 := hIt (by omega : 1 < 3) (by omega : 1 < 3) w
    simp only [show 1 + 1 < 3 by omega, ↓reduceIte, Nat.choose_succ_self_right] at h11
    have hD1_z2 : D 1 (z ^ 2) = 2 * z := by rw [sq, hN.apply_one_mul (by omega), hD_z.2.1]; ring
    rw [hD_w1, map_neg, hD1_z2, hD_w2, show 1 + 1 = 2 from rfl, two_smul] at h11
    have hpB : ((3 : ℕ) : B) = 0 := by
      rw [← map_natCast (algebraMap (ZMod 3) B), CharP.cast_eq_zero (ZMod 3) 3, map_zero]
    have h3z : (3 : B) * z = 0 := mod_cast show ((3 : ℕ) : B) * z = 0 by rw [hpB, zero_mul]
    exact hz_ne (by linear_combination -h11 - h3z)
  have hproj_not_const : (∑ i ∈ Finset.range 3, (-z) ^ i * D i w) ∉ D.constSubalgebra := by
    have hsum_eq : ∑ i ∈ Finset.range 3, (-z) ^ i * D i w = w := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hD_w0, hD_w1, hD_w2]
      calc (-z) ^ 0 * w + (-z) ^ 1 * -(z ^ 2) + (-z) ^ 2 * z = w + z ^ 3 + z ^ 3 := by ring
        _ = w := by rw [hz3, add_zero, add_zero]
    rw [hsum_eq, mem_constSubalgebra_iff]; exact fun hmem ↦ by
      have := hmem 2 (by omega) (by omega); rw [hD_w2] at this; exact hz_ne this
  -- Step 5: Witness failure of Wronskian descent (`w * D i z = D i (w * z)` with `D 2 w ≠ 0`).
  have hΦ_wz : Φ (w * z) =
      Ideal.Quotient.mk _ (Polynomial.C (w * z) + Polynomial.C w * Polynomial.X) := by
    rw [map_mul, hΦ_w, hΦ_z, ← map_mul, Ideal.Quotient.eq, mem_span_X_pow_iff]; intro i hi
    have hpoly : (Polynomial.C w - Polynomial.C (z ^ 2) * Polynomial.X +
          Polynomial.C z * Polynomial.X ^ 2) * (Polynomial.C z + Polynomial.X) -
        (Polynomial.C (w * z) + Polynomial.C w * Polynomial.X) =
        -(Polynomial.C (z ^ 3)) * Polynomial.X + Polynomial.C z * Polynomial.X ^ 3 := by
      calc _ = (Polynomial.C w * Polynomial.C z - Polynomial.C (w * z)) +
            (Polynomial.C z * Polynomial.C z - Polynomial.C (z ^ 2)) * Polynomial.X ^ 2 -
            Polynomial.C z * Polynomial.C (z ^ 2) * Polynomial.X +
              Polynomial.C z * Polynomial.X ^ 3 := by ring
        _ = _ := by
          rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← sq, ← pow_succ']; ring
    rw [hpoly, hz3, map_zero, neg_zero, zero_mul, zero_add, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right (by omega)]
  have hrel : ∀ i < 3, ∑ _c : Fin 1, w * D i z = D i (w * z) := fun i hi ↦ by
    rw [Finset.sum_const, Finset.card_fin, one_smul,
      show D i (w * z) = truncPolyCoeff (R := ZMod 3) 3 i (Φ (w * z)) from
        ofTruncPolyAlgHom_apply Φ i (w * z), hΦ_wz, truncPolyCoeff_mk, ite_eq_left hi]
    rcases i with _ | _ | i
    · simp [hD_z.1]
    · simp [hD_z.2.1]
    · obtain rfl : i = 0 := by omega
      rw [hD_z.2.2, mul_zero, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by omega),
        Polynomial.coeff_C_mul_X, ite_eq_right (by omega), add_zero]
  have hdet1 : IsUnit (Matrix.of fun (_ _ : Fin 1) ↦ D 1 z).det := by
    rw [Matrix.det_unique, Matrix.of_apply, hD_z.2.1]; exact isUnit_one
  refine ⟨D, z, w, hN, hnotIt, hz3, hD_z.2.1, fun i _ _ ↦ ?_, hproj_not_const, hdet1, hrel, ?_⟩
  · obtain rfl : i = 2 := by omega
    exact hD_z.2.2
  · rw [hD_w2]; exact hz_ne

/-- Sharpness of `IsIterative` in both `taylorProjector` and `apply_eq_zero_of_mulVec_eq_zero`:
over `ZMod 3`, there exist a finite commutative `(ZMod 3)`-algebra `B`, a normalized,
*non-iterative* `D : TruncHigherDerivation (ZMod 3) B 3`, and elements `z, w ∈ B` witnessing the
failure of `taylorProjector` to map into constants and of Wronskian descent. -/
theorem exists_not_isIterative_counterexamples :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (ZMod 3) B)
      (D : TruncHigherDerivation (ZMod 3) B 3) (z w : B),
      D.IsNormalized ∧ ¬ D.IsIterative ∧
      z ^ 3 = 0 ∧ D 1 z = 1 ∧ (∀ i, 1 < i → i < 3 → D i z = 0) ∧
      (∑ i ∈ Finset.range 3, (-z) ^ i * D i w) ∉ D.constSubalgebra ∧
      IsUnit (Matrix.of fun (_ _ : Fin 1) ↦ D 1 z).det ∧
      (∀ i < 3, ∑ _c : Fin 1, w * D i z = D i (w * z)) ∧
      D 2 w ≠ 0 := by
  let B₀ := (ZMod 3)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod 3)[X]) ^ 3}
  let B := B₀[X] ⧸ Ideal.span {(Polynomial.X : B₀[X]) ^ 3}
  obtain ⟨D, z, w, h⟩ :=
    exists_not_isIterative_counterexamples_aux B₀ B AlgEquiv.refl AlgEquiv.refl
  exact ⟨B, inferInstance, inferInstance, D, z, w, h⟩

end Witnesses

end TruncHigherDerivation
end Algebra
