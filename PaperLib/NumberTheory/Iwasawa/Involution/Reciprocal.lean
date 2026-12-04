module

public import PaperLib.NumberTheory.Iwasawa.Involution.Basic

/-!
# Normalized Iwasawa Reciprocal Polynomials

Over a local commutative ring `O` with maximal ideal `𝔪`, applying `Iwasawa.involution O` to a
distinguished polynomial `F ∈ O[X]` yields, up to an explicit power-series unit, a monic
distinguished polynomial `Iwasawa.iwasawaReciprocal F` (denoted `F^*`) of the same degree. This
module defines `Iwasawa.iwasawaReciprocal` over any commutative ring `R`, proves that `(-1)^d F(-1)`
and `F(-1)` are units when `F` is distinguished over a local ring `O`, and establishes monicity,
degree preservation, distinguishedness, explicit unit factorization of `ι_O(F)`, multiplicativity
`(F * G)^* = F^* * G^*`, and involutivity `(F^*)^* = F`.

## Main declarations

* `Iwasawa.iwasawaReciprocal`: the normalized Iwasawa reciprocal polynomial `F^* ∈ R[X]`.
* `Iwasawa.isUnit_neg_one_pow_mul_eval_neg_one`, `Iwasawa.isUnit_eval_neg_one`: unit evaluations
  at `-1` for polynomials distinguished at `maximalIdeal O`.
* `Iwasawa.natDegree_iwasawaReciprocal`, `Iwasawa.monic_iwasawaReciprocal`,
  `Iwasawa.isDistinguishedAt_iwasawaReciprocal`: degree preservation, monicity, and
  distinguishedness of `F^*`.
* `Iwasawa.one_add_X_pow_mul_involution_coe`, `Iwasawa.involution_coe_eq`,
  `Iwasawa.associated_involution_coe`, `Iwasawa.span_involution_coe`: unit factorization and
  principal-ideal image of `F` under `Iwasawa.involution O`.
* `Iwasawa.iwasawaReciprocal_mul`, `Iwasawa.iwasawaReciprocal_pow`,
  `Iwasawa.iwasawaReciprocal_prod`, `Iwasawa.iwasawaReciprocal_iwasawaReciprocal`:
  multiplicativity and involutivity of `F ↦ F^*` on distinguished polynomials.
-/

public section

open Polynomial
open scoped PowerSeries

namespace Iwasawa

private lemma associated_of_unit_mul {M : Type*} [CommMonoid M] {u x y : M} (hu : IsUnit u)
    (h : x = u * y) : Associated x y :=
  Associated.symm ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm, h]⟩

private lemma span_singleton_eq_of_associated {A : Type*} [CommSemiring A] {a b : A}
    (h : Associated a b) : Ideal.span {a} = Ideal.span {b} :=
  le_antisymm (Ideal.span_singleton_le_span_singleton.mpr h.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr h.dvd)

private lemma isUnit_one_add_X (R : Type*) [CommRing R] : IsUnit (1 + PowerSeries.X : R⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private theorem isUnit_inverse_one_add_X (R : Type*) [CommRing R] :
    IsUnit (Ring.inverse (1 + PowerSeries.X : R⟦X⟧)) :=
  isUnit_iff_exists_inv.mpr ⟨1 + PowerSeries.X, Ring.inverse_mul_cancel _ (isUnit_one_add_X R)⟩

section ReciprocalPolynomial

/-- The normalized Iwasawa reciprocal polynomial `F^*(X)` of `F ∈ R[X]`, totalized via
`Ring.inverse ((-1) ^ deg F * F(-1))` over any commutative ring `R`. -/
noncomputable def iwasawaReciprocal {R : Type*} [CommRing R] (F : R[X]) : R[X] :=
  Polynomial.C (Ring.inverse ((-1 : R) ^ F.natDegree * F.eval (-1))) *
    ∑ i ∈ Finset.range (F.natDegree + 1),
      Polynomial.C ((-1 : R) ^ (F.natDegree - i) * F.coeff i) *
        Polynomial.X ^ i * (1 + Polynomial.X) ^ (F.natDegree - i)

/-- Definitional expansion of `Iwasawa.iwasawaReciprocal`. -/
theorem iwasawaReciprocal_def {R : Type*} [CommRing R] (F : R[X]) :
    iwasawaReciprocal F =
      Polynomial.C (Ring.inverse ((-1 : R) ^ F.natDegree * F.eval (-1))) *
        ∑ i ∈ Finset.range (F.natDegree + 1),
          Polynomial.C ((-1 : R) ^ (F.natDegree - i) * F.coeff i) *
            Polynomial.X ^ i * (1 + Polynomial.X) ^ (F.natDegree - i) :=
  (rfl)

/-- The Iwasawa reciprocal of the zero polynomial is `0`. -/
@[simp, grind =]
theorem iwasawaReciprocal_zero {R : Type*} [CommRing R] : iwasawaReciprocal (0 : R[X]) = 0 := by
  simp [iwasawaReciprocal_def]

/-- The Iwasawa reciprocal of the constant polynomial `1` is `1`. -/
@[simp, grind =]
theorem iwasawaReciprocal_one {R : Type*} [CommRing R] : iwasawaReciprocal (1 : R[X]) = 1 := by
  simp [iwasawaReciprocal_def]

/-- Since `1 + X` vanishes at `-1`, the totalized reciprocal `iwasawaReciprocal (1 + X)` is `0`. -/
theorem iwasawaReciprocal_one_add_X (R : Type*) [CommRing R] :
    iwasawaReciprocal (1 + Polynomial.X : R[X]) = 0 := by
  have hev : (1 + Polynomial.X : R[X]).eval (-1) = 0 := by simp
  rw [iwasawaReciprocal_def, hev, mul_zero, Ring.inverse_zero, map_zero, zero_mul]

private lemma neg_one_pow_sub {R : Type*} [CommRing R] {d i : ℕ} (hi : i ≤ d) :
    (-1 : R) ^ (d - i) = (-1 : R) ^ d * (-1 : R) ^ i := by
  have hd : d = d - i + i := (Nat.sub_add_cancel hi).symm
  conv_rhs => rw [hd]
  rw [pow_add, mul_assoc, ← mul_pow]
  simp

private lemma coeff_X_pow_mul_one_add_X_pow_of_gt {R : Type*} [CommRing R] {d i k : ℕ}
    (hi : i ≤ d) (hk : d < k) :
    (Polynomial.X ^ i * (1 + Polynomial.X) ^ (d - i) : R[X]).coeff k = 0 := by
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left (hi.trans hk.le), Polynomial.coeff_one_add_X_pow,
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma coeff_X_pow_mul_one_add_X_pow_self {R : Type*} [CommRing R] {d i : ℕ} (hi : i ≤ d) :
    (Polynomial.X ^ i * (1 + Polynomial.X) ^ (d - i) : R[X]).coeff d = 1 := by
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left hi, Polynomial.coeff_one_add_X_pow,
    Nat.choose_self, Nat.cast_one]

private lemma C_neg_one_pow (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.C ((-1 : R) ^ k) = (-1 : R⟦X⟧) ^ k := by
  rw [map_pow, map_neg, map_one]

private theorem coeff_iwasawaReciprocal_eq_zero_of_gt {O : Type*} [CommRing O] {F : O[X]} {k : ℕ}
    (hk : F.natDegree < k) :
    (iwasawaReciprocal F).coeff k = 0 := by
  rw [iwasawaReciprocal_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  suffices h0 : ∑ i ∈ Finset.range (F.natDegree + 1),
      (Polynomial.C ((-1 : O) ^ (F.natDegree - i) * F.coeff i) *
        Polynomial.X ^ i * (1 + Polynomial.X) ^ (F.natDegree - i)).coeff k = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_pow_mul_one_add_X_pow_of_gt hi' hk, mul_zero]

section LocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- For `F ∈ O[X]` distinguished at `maximalIdeal O`, `(-1) ^ deg F * F(-1)` lies in
`1 + maximalIdeal O` and is therefore a unit of `O`. -/
theorem isUnit_neg_one_pow_mul_eval_neg_one {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    IsUnit ((-1 : O) ^ F.natDegree * F.eval (-1)) := by
  set d := F.natDegree
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hF.monic.coeff_natDegree, one_mul,
    mul_add, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hs : (-1 : O) ^ d * (∑ i ∈ Finset.range d, F.coeff i * (-1 : O) ^ i) ∈
      IsLocalRing.maximalIdeal O := by
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i hi ↦ ?_)
    exact Ideal.mul_mem_right _ _ (hF.1.mem (Finset.mem_range.mp hi))
  by_contra hnu
  have hmem : (-1 : O) ^ d * (∑ i ∈ Finset.range d, F.coeff i * (-1 : O) ^ i) + 1 ∈
      IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
  have h1 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by simpa using Ideal.sub_mem _ hmem hs
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- For `F ∈ O[X]` distinguished at `maximalIdeal O`, `F(-1)` is a unit of `O`. -/
theorem isUnit_eval_neg_one {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) : IsUnit (F.eval (-1)) := by
  have heq : F.eval (-1) = (-1 : O) ^ F.natDegree * ((-1 : O) ^ F.natDegree * F.eval (-1)) := by
    rw [← mul_assoc, ← mul_pow]
    simp
  exact heq ▸ (IsUnit.pow _ isUnit_one.neg).mul (isUnit_neg_one_pow_mul_eval_neg_one hF)

private theorem coeff_iwasawaReciprocal_natDegree {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    (iwasawaReciprocal F).coeff F.natDegree = 1 := by
  set d := F.natDegree
  rw [iwasawaReciprocal_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hsum : (∑ i ∈ Finset.range (d + 1),
      (Polynomial.C ((-1 : O) ^ (d - i) * F.coeff i) *
        Polynomial.X ^ i * (1 + Polynomial.X) ^ (d - i)).coeff d) =
      (-1 : O) ^ d * F.eval (-1) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_pow_mul_one_add_X_pow_self hi', mul_one,
      neg_one_pow_sub hi']
    ring
  rw [hsum]
  exact Ring.inverse_mul_cancel _ (isUnit_neg_one_pow_mul_eval_neg_one hF)

/-- For `F ∈ O[X]` distinguished at `maximalIdeal O`, `iwasawaReciprocal F` has `natDegree` equal
to `F.natDegree`. -/
@[simp, grind =]
theorem natDegree_iwasawaReciprocal {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    (iwasawaReciprocal F).natDegree = F.natDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
      coeff_iwasawaReciprocal_eq_zero_of_gt hk) ?_
  rw [coeff_iwasawaReciprocal_natDegree hF]
  exact one_ne_zero

/-- For `F ∈ O[X]` distinguished at `maximalIdeal O`, `iwasawaReciprocal F` is monic. -/
theorem monic_iwasawaReciprocal {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) : (iwasawaReciprocal F).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_iwasawaReciprocal hF,
    coeff_iwasawaReciprocal_natDegree hF]

/-- For `F ∈ O[X]` distinguished at `maximalIdeal O`, `iwasawaReciprocal F` is distinguished at
`maximalIdeal O`. -/
theorem isDistinguishedAt_iwasawaReciprocal {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    (iwasawaReciprocal F).IsDistinguishedAt (IsLocalRing.maximalIdeal O) := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_iwasawaReciprocal hF⟩
  rw [natDegree_iwasawaReciprocal hF] at hk
  set d := F.natDegree
  rw [iwasawaReciprocal_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Finset.sum_range_succ]
  have htop : (Polynomial.C ((-1 : O) ^ (d - d) * F.coeff d) *
      Polynomial.X ^ d * (1 + Polynomial.X) ^ (d - d)).coeff k = 0 := by
    rw [Nat.sub_self, pow_zero, one_mul, pow_zero, mul_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_right hk.ne, mul_zero]
  rw [htop, add_zero]
  refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i hi ↦ ?_)
  rw [mul_assoc, Polynomial.coeff_C_mul, mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hF.1.mem (Finset.mem_range.mp hi)))

/-- Denominator-cleared unit factorization `(1 + X) ^ deg F * ι_O(F) = C(F(-1)) * F^*(X)` in
`O⟦X⟧` for `F` distinguished at `maximalIdeal O`. -/
theorem one_add_X_pow_mul_involution_coe {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    (1 + PowerSeries.X) ^ F.natDegree * involution O (F : O⟦X⟧) =
      PowerSeries.C (F.eval (-1)) * (iwasawaReciprocal F : O⟦X⟧) := by
  set d := F.natDegree
  have hFsum : (F : O⟦X⟧) =
      ∑ i ∈ Finset.range (d + 1), PowerSeries.C (F.coeff i) * PowerSeries.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow F]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hFsum, map_sum, Finset.mul_sum]
  have hlhs : ∀ i ∈ Finset.range (d + 1),
      (1 + PowerSeries.X : O⟦X⟧) ^ d *
        involution O (PowerSeries.C (F.coeff i) * PowerSeries.X ^ i) =
      (-1 : O⟦X⟧) ^ d *
        (PowerSeries.C ((-1 : O) ^ (d - i) * F.coeff i) *
          PowerSeries.X ^ i * (1 + PowerSeries.X) ^ (d - i)) := by
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hd : d = (d - i) + i := (Nat.sub_add_cancel hi').symm
    rw [map_mul, involution_C, map_pow, involution_X]
    conv_lhs => rw [hd, pow_add]
    have hpow : (1 + PowerSeries.X : O⟦X⟧) ^ i * involutionParam O ^ i = (-PowerSeries.X) ^ i := by
      rw [← mul_pow, one_add_X_mul_involutionParam]
    have hsign : (-PowerSeries.X : O⟦X⟧) ^ i =
        PowerSeries.C ((-1 : O) ^ i) * PowerSeries.X ^ i := by
      rw [C_neg_one_pow, neg_eq_neg_one_mul, mul_pow]
    have h1 : (1 + PowerSeries.X : O⟦X⟧) ^ (d - i) * (1 + PowerSeries.X) ^ i *
        (PowerSeries.C (F.coeff i) * involutionParam O ^ i) =
        PowerSeries.C (F.coeff i) * ((1 + PowerSeries.X) ^ i * involutionParam O ^ i) *
          (1 + PowerSeries.X) ^ (d - i) := by ring
    rw [h1, hpow, hsign, neg_one_pow_sub hi']
    have hC : (-1 : O⟦X⟧) ^ d * PowerSeries.C ((-1 : O) ^ d * (-1 : O) ^ i * F.coeff i) =
        PowerSeries.C (F.coeff i) * PowerSeries.C ((-1 : O) ^ i) := by
      rw [← C_neg_one_pow, ← map_mul, ← map_mul]
      congr 1
      have h2 : (-1 : O) ^ d * ((-1 : O) ^ d * (-1 : O) ^ i * F.coeff i) =
          ((-1 : O) * (-1)) ^ d * (F.coeff i * (-1 : O) ^ i) := by
        rw [mul_pow]
        ring
      simpa using h2
    linear_combination -hC * PowerSeries.X ^ i * (1 + PowerSeries.X) ^ (d - i)
  rw [Finset.sum_congr rfl hlhs, ← Finset.mul_sum]
  have hrhs : PowerSeries.C ((-1 : O) ^ d * F.eval (-1)) * (iwasawaReciprocal F : O⟦X⟧) =
      ∑ i ∈ Finset.range (d + 1),
        PowerSeries.C ((-1 : O) ^ (d - i) * F.coeff i) *
          PowerSeries.X ^ i * (1 + PowerSeries.X) ^ (d - i) := by
    rw [iwasawaReciprocal_def, Polynomial.coe_mul, Polynomial.coe_C, ← mul_assoc, ← map_mul,
      Ring.mul_inverse_cancel _ (isUnit_neg_one_pow_mul_eval_neg_one hF), map_one, one_mul,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [d, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_add, Polynomial.coe_one, map_mul,
      C_neg_one_pow]
  rw [← hrhs, ← mul_assoc]
  congr 1
  rw [← C_neg_one_pow, ← map_mul, ← mul_assoc, ← mul_pow]
  simp

/-- Explicit unit factorization of `ι_O(F)` in `O⟦X⟧` for `F` distinguished at `maximalIdeal O`:
`ι_O(F) = (-1) ^ deg F * C((-1) ^ deg F * F(-1)) * ((1 + X)⁻¹) ^ deg F * F^*(X)`. -/
theorem involution_coe_eq {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    involution O (F : O⟦X⟧) =
      (-1) ^ F.natDegree * PowerSeries.C ((-1 : O) ^ F.natDegree * F.eval (-1)) *
        Ring.inverse (1 + PowerSeries.X) ^ F.natDegree * (iwasawaReciprocal F : O⟦X⟧) := by
  have hC : PowerSeries.C (F.eval (-1)) =
      (-1 : O⟦X⟧) ^ F.natDegree * PowerSeries.C ((-1 : O) ^ F.natDegree * F.eval (-1)) := by
    rw [← C_neg_one_pow, ← map_mul, ← mul_assoc, ← mul_pow]
    simp
  refine ((isUnit_one_add_X O).pow F.natDegree).mul_left_cancel ?_
  rw [one_add_X_pow_mul_involution_coe hF, hC]
  have hcancel : (1 + PowerSeries.X : O⟦X⟧) ^ F.natDegree *
      Ring.inverse (1 + PowerSeries.X) ^ F.natDegree = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ (isUnit_one_add_X O), one_pow]
  linear_combination
    (-1 : O⟦X⟧) ^ F.natDegree * PowerSeries.C ((-1 : O) ^ F.natDegree * F.eval (-1)) *
      (iwasawaReciprocal F : O⟦X⟧) * hcancel.symm

/-- For `F ∈ O[X]` distinguished at `maximalIdeal O`, `involution O (F : O⟦X⟧)` is associated to
`(iwasawaReciprocal F : O⟦X⟧)` in `O⟦X⟧`. -/
theorem associated_involution_coe {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    Associated (involution O (F : O⟦X⟧)) (iwasawaReciprocal F : O⟦X⟧) := by
  have hu : IsUnit ((-1 : O⟦X⟧) ^ F.natDegree *
      PowerSeries.C ((-1 : O) ^ F.natDegree * F.eval (-1)) *
      Ring.inverse (1 + PowerSeries.X) ^ F.natDegree) :=
    ((IsUnit.pow _ isUnit_one.neg).mul
      ((isUnit_neg_one_pow_mul_eval_neg_one hF).map PowerSeries.C)).mul
      ((isUnit_inverse_one_add_X O).pow _)
  exact associated_of_unit_mul hu (involution_coe_eq hF)

/-- The principal ideal `(F)` in `O⟦X⟧` maps under `involution O` to `(iwasawaReciprocal F)`. -/
theorem span_involution_coe {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    Ideal.span {involution O (F : O⟦X⟧)} = Ideal.span {(iwasawaReciprocal F : O⟦X⟧)} :=
  span_singleton_eq_of_associated (associated_involution_coe hF)

/-- **Multiplicativity of the Iwasawa reciprocal polynomial.** -/
theorem iwasawaReciprocal_mul {F G : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O))
    (hG : G.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    iwasawaReciprocal (F * G) = iwasawaReciprocal F * iwasawaReciprocal G := by
  have hFG : (F * G).IsDistinguishedAt (IsLocalRing.maximalIdeal O) := hF.mul hG
  have hdeg : (F * G).natDegree = F.natDegree + G.natDegree := hF.monic.natDegree_mul hG.monic
  have hu : IsUnit (PowerSeries.C ((F * G).eval (-1)) : O⟦X⟧) :=
    (isUnit_eval_neg_one hFG).map PowerSeries.C
  refine Polynomial.coe_inj.mp (hu.mul_left_cancel ?_)
  rw [← one_add_X_pow_mul_involution_coe hFG, hdeg, pow_add, Polynomial.coe_mul, map_mul,
    mul_mul_mul_comm, one_add_X_pow_mul_involution_coe hF, one_add_X_pow_mul_involution_coe hG,
    Polynomial.eval_mul, map_mul, Polynomial.coe_mul, mul_mul_mul_comm]

/-- Powers commute with `iwasawaReciprocal` on distinguished polynomials. -/
theorem iwasawaReciprocal_pow {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) (n : ℕ) :
    iwasawaReciprocal (F ^ n) = iwasawaReciprocal F ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, iwasawaReciprocal_mul (hF.pow n) hF, ih, pow_succ]

/-- Finite products commute with `iwasawaReciprocal` on families of distinguished polynomials. -/
theorem iwasawaReciprocal_prod {ι : Type*} (s : Finset ι) (f : ι → O[X])
    (hf : ∀ i ∈ s, (f i).IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    iwasawaReciprocal (∏ i ∈ s, f i) = ∏ i ∈ s, iwasawaReciprocal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      iwasawaReciprocal_mul (hf a (Finset.mem_insert_self a s))
        (Polynomial.isDistinguishedAt_prod fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Involutivity of the Iwasawa reciprocal polynomial.** -/
@[simp, grind =]
theorem iwasawaReciprocal_iwasawaReciprocal {F : O[X]}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    iwasawaReciprocal (iwasawaReciprocal F) = F := by
  set G := iwasawaReciprocal F
  have hG : G.IsDistinguishedAt (IsLocalRing.maximalIdeal O) :=
    isDistinguishedAt_iwasawaReciprocal hF
  have hdeg : G.natDegree = F.natDegree := natDegree_iwasawaReciprocal hF
  have h1 := congrArg (fun s : O⟦X⟧ ↦ (1 + PowerSeries.X) ^ F.natDegree * involution O s)
    (one_add_X_pow_mul_involution_coe hF)
  simp only [map_mul, involution_involution, involution_C] at h1
  rw [← mul_assoc, one_add_X_pow_mul_involution_one_add_X_pow, one_mul,
    mul_left_comm ((1 + PowerSeries.X) ^ F.natDegree), ← hdeg,
    one_add_X_pow_mul_involution_coe hG, ← mul_assoc, ← map_mul] at h1
  have hpoly : F = Polynomial.C (F.eval (-1) * G.eval (-1)) * iwasawaReciprocal G :=
    Polynomial.coe_inj.mp (by simpa [Polynomial.coe_mul, Polynomial.coe_C] using h1)
  have hlead := congrArg (fun P : O[X] ↦ P.coeff F.natDegree) hpoly
  rw [hF.monic.coeff_natDegree, Polynomial.coeff_C_mul, ← hdeg,
    coeff_iwasawaReciprocal_natDegree hG, mul_one] at hlead
  rw [hpoly, ← hlead, map_one, one_mul]

end LocalRing

end ReciprocalPolynomial

end Iwasawa
