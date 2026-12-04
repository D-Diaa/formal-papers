module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Cast.Field
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite Free Additive Convolution and Finite Free Cumulants

This module develops the algebraic core of finite free probability for degree-$d$ polynomials over
a commutative ring or characteristic-zero field, following Marcus--Spielman--Srivastava and
Arizmendi--Perales:

1. **Signed reverse coefficients** (`Polynomial.signedCoeff`) and **polynomial dilation**
   (`Polynomial.dilate`), preserving monicity, degree, and scaling roots multiplicatively.
2. **Finite free additive convolution** (`Polynomial.finiteFreeAddConv`) and its iterated powers
   (`Polynomial.finiteFreeAddConvPow`), proved commutative, associative, unital with identity
   $X^d$, and equivariant under dilation and field embeddings.
3. **Finite free generating series, truncated $R$-transform, and finite free cumulants**
   (`Polynomial.finiteFreeGenSeries`, `Polynomial.finiteFreeRTransformSeries`,
   `Polynomial.finiteFreeRTransform`, `Polynomial.finiteFreeCumulant`), proving the logarithmic
   derivative identity $\mathcal{R}_p^d(s) \equiv -\frac{1}{d}\frac{\partial}{\partial s}
   \ln G_p^d(s)$, homogeneity $\kappa_k(D_\lambda p) = \lambda^k \kappa_k(p)$, additivity
   $\kappa_k(p \boxplus_d q) = \kappa_k(p) + \kappa_k(q)$, and low-order formulas.

## Main declarations

* `Polynomial.signedCoeff`, `Polynomial.signedCoeff_def`, `Polynomial.eq_sum_signedCoeff`,
  `Polynomial.signedCoeff_eq_esymm_roots`.
* `Polynomial.dilate`, `Polynomial.dilate_def`, `Polynomial.eval_dilate`,
  `Polynomial.signedCoeff_dilate`, `Polynomial.roots_dilate`.
* `Polynomial.finiteFreeAddConv`, `Polynomial.finiteFreeAddConv_def`,
  `Polynomial.finiteFreeAddConv_comm`, `Polynomial.finiteFreeAddConv_assoc`,
  `Polynomial.finiteFreeAddConv_X_pow`, `Polynomial.dilate_finiteFreeAddConv`,
  `Polynomial.finiteFreeAddConvPow`.
* `Polynomial.finiteFreeGenSeries`, `Polynomial.coeff_finiteFreeGenSeries_finiteFreeAddConv`,
  `Polynomial.finiteFreeRTransformSeries`, `Polynomial.finiteFreeRTransform`,
  `Polynomial.finiteFreeCumulant`, `Polynomial.finiteFreeCumulant_eq_coeff_logOf`,
  `Polynomial.finiteFreeCumulant_dilate`, `Polynomial.finiteFreeCumulant_finiteFreeAddConv`,
  `Polynomial.finiteFreeCumulant_finiteFreeAddConvPow`,
  `Polynomial.finiteFreeCumulant_one`, `Polynomial.finiteFreeCumulant_two`,
  `Polynomial.finiteFreeCumulant_three`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Nat PowerSeries

namespace Polynomial

/-! ### 1. Signed reverse coefficients and polynomial dilation -/

section SignedCoeff

variable {R : Type*} [CommRing R]

/-- The `i`-th signed reverse coefficient `a_i^p = (-1)^i · p.coeff (d - i)` of a degree-`d`
polynomial `p(x) = ∑_{i=0}^d (-1)^i a_i^p x^{d-i}`. -/
def signedCoeff (d : ℕ) (p : R[X]) (i : ℕ) : R :=
  (-1 : R) ^ i * p.coeff (d - i)

/-- Definitional unfolding of `Polynomial.signedCoeff`. -/
theorem signedCoeff_def (d : ℕ) (p : R[X]) (i : ℕ) :
    signedCoeff d p i = (-1 : R) ^ i * p.coeff (d - i) := rfl

@[simp, grind =]
theorem signedCoeff_zero (d : ℕ) (p : R[X]) : signedCoeff d p 0 = p.coeff d := by
  simp [signedCoeff_def]

theorem signedCoeff_zero_of_monic {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d) :
    signedCoeff d p 0 = 1 := by
  rw [signedCoeff_zero, ← hd]; exact hp.leadingCoeff

/-- Signed reverse coefficients of `X ^ d` vanish for `1 ≤ i ≤ d`. -/
theorem signedCoeff_X_pow {d i : ℕ} (hi : i ≤ d) :
    signedCoeff d (X ^ d : R[X]) i = if i = 0 then 1 else 0 := by
  rw [signedCoeff_def, coeff_X_pow]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have hne : d - i ≠ d := by omega
    simp [hi0, hne]

/-- Reconstruct a polynomial of degree at most `d` from its signed reverse coefficients. -/
theorem eq_sum_signedCoeff {d : ℕ} {p : R[X]} (hd : p.natDegree ≤ d) :
    p = ∑ i ∈ range (d + 1), C ((-1 : R) ^ i * signedCoeff d p i) * X ^ (d - i) := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ d
  · rw [Finset.sum_eq_single (d - k)]
    · have h1 : d - (d - k) = k := by omega
      rw [ite_eq_left h1.symm, signedCoeff_def, h1, ← mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_mul]
    · intro i hi hne
      rw [mem_range] at hi
      exact ite_eq_right (by omega)
    · intro hnot
      exact absurd (mem_range.mpr (by omega)) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (not_le.mp hk)), Finset.sum_eq_zero]
    intro i hi
    rw [mem_range] at hi
    exact ite_eq_right (by omega)

/-- Evaluation of a polynomial of degree at most `d` via its signed reverse coefficients. -/
theorem eval_eq_sum_signedCoeff {d : ℕ} {p : R[X]} (hd : p.natDegree ≤ d) (x : R) :
    p.eval x = ∑ i ∈ range (d + 1), (-1 : R) ^ i * signedCoeff d p i * x ^ (d - i) := by
  conv_lhs => rw [eq_sum_signedCoeff hd]
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]

/-- Signed reverse coefficients are functorial under ring homomorphisms. -/
@[simp]
theorem signedCoeff_map {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) (p : R[X]) (i : ℕ) :
    signedCoeff d (p.map f) i = f (signedCoeff d p i) := by
  simp [signedCoeff_def]

/-- Vieta's formula for signed reverse coefficients: when a monic polynomial `p` of degree `d`
splits (i.e. `p.roots.card = d`), `signedCoeff d p i` equals the `i`-th elementary symmetric
function of `p.roots`. -/
theorem signedCoeff_eq_esymm_roots [IsDomain R] {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) {i : ℕ} (hi : i ≤ d) :
    signedCoeff d p i = p.roots.esymm i := by
  have hprod : p = (p.roots.map fun r ↦ X - C r).prod := by
    have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (hcard.trans hd.symm)
    simpa using h.symm
  rw [signedCoeff_def]
  have hcoeff := congrArg (fun q : R[X] ↦ q.coeff (d - i)) hprod
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, hcard, finsetSum_coeff] at hcoeff
  have hsum :
      (∑ j ∈ range (d + 1), ((-1 : R[X]) ^ j * (C (p.roots.esymm j) * X ^ (d - j))).coeff (d - i)) =
        (-1 : R) ^ i * p.roots.esymm i := by
    rw [Finset.sum_eq_single i]
    · rw [show (-1 : R[X]) ^ i = C ((-1 : R) ^ i) by simp, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j hj hne
      rw [mem_range] at hj
      rw [show (-1 : R[X]) ^ j = C ((-1 : R) ^ j) by simp, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hnot
      exact absurd (mem_range.mpr (by omega)) hnot
  rw [hsum] at hcoeff
  rw [hcoeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end SignedCoeff

section Dilate

variable {R : Type*} [CommSemiring R]

/-- The degree-`d` polynomial dilation `D_a p(x) = a^d p(x / a)`, defined algebraically as
`∑_{i=0}^d a^{d-i} p_i X^i` without division so it is well-defined for all `a : R`. -/
def dilate (d : ℕ) (a : R) (p : R[X]) : R[X] :=
  ∑ i ∈ range (d + 1), C (a ^ (d - i) * p.coeff i) * X ^ i

/-- Definitional unfolding of `Polynomial.dilate`. -/
theorem dilate_def (d : ℕ) (a : R) (p : R[X]) :
    dilate d a p = ∑ i ∈ range (d + 1), C (a ^ (d - i) * p.coeff i) * X ^ i := rfl

/-- Coefficient formula for `Polynomial.dilate`. -/
@[simp, grind =]
theorem coeff_dilate (d : ℕ) (a : R) (p : R[X]) (k : ℕ) :
    (dilate d a p).coeff k = if k ≤ d then a ^ (d - k) * p.coeff k else 0 := by
  rw [dilate_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro i _ hne; exact ite_eq_right hne.symm
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hk, Finset.sum_eq_zero]
    intro i hi; rw [mem_range] at hi; exact ite_eq_right (by omega)

theorem natDegree_dilate_le (d : ℕ) (a : R) (p : R[X]) : (dilate d a p).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_dilate, ite_eq_right (not_le.mpr hk)]

theorem dilate_one {d : ℕ} {p : R[X]} (hd : p.natDegree ≤ d) : dilate d 1 p = p := by
  ext k
  rw [coeff_dilate]
  by_cases hk : k ≤ d
  · simp [hk]
  · rw [ite_eq_right hk, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (not_le.mp hk))]

theorem dilate_mul (d : ℕ) (a b : R) (p : R[X]) :
    dilate d (a * b) p = dilate d a (dilate d b p) := by
  ext k
  simp only [coeff_dilate]
  split_ifs with hk
  · rw [mul_pow, mul_assoc]
  · rfl

theorem dilate_zero (d : ℕ) (p : R[X]) : dilate d 0 p = C (p.coeff d) * X ^ d := by
  ext k
  rw [coeff_dilate, coeff_C_mul_X_pow]
  by_cases hk : k = d
  · subst hk; simp
  · by_cases hle : k ≤ d
    · have hne : d - k ≠ 0 := by omega
      simp [hle, hk, zero_pow hne]
    · simp [hle, hk]

theorem dilate_monic [Nontrivial R] {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (a : R) : (dilate d a p).Monic := by
  have hlead : (dilate d a p).coeff d = 1 := by
    rw [coeff_dilate, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, ← hd]
    exact hp.leadingCoeff
  have hdeg : (dilate d a p).natDegree = d :=
    le_antisymm (natDegree_dilate_le d a p)
      (le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
  rw [Monic, leadingCoeff, hdeg, hlead]

theorem natDegree_dilate [Nontrivial R] {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (a : R) : (dilate d a p).natDegree = d := by
  refine le_antisymm (natDegree_dilate_le d a p) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_dilate, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, ← hd]
  change p.leadingCoeff ≠ 0
  rw [hp.leadingCoeff]
  exact one_ne_zero

/-- Dilation commutes with ring homomorphisms. -/
@[simp]
theorem map_dilate {S : Type*} [CommSemiring S] (f : R →+* S) (d : ℕ) (a : R) (p : R[X]) :
    (dilate d a p).map f = dilate d (f a) (p.map f) := by
  ext k
  simp only [coeff_map, coeff_dilate]
  split_ifs <;> simp

end Dilate

section DilateRing

variable {R : Type*} [CommRing R]

/-- Dilation scales the `i`-th signed reverse coefficient by `a ^ i`. -/
@[simp]
theorem signedCoeff_dilate (d : ℕ) (a : R) (p : R[X]) {i : ℕ} (hi : i ≤ d) :
    signedCoeff d (dilate d a p) i = a ^ i * signedCoeff d p i := by
  rw [signedCoeff_def, coeff_dilate, ite_eq_left (Nat.sub_le d i), Nat.sub_sub_self hi,
    signedCoeff_def]
  ring

end DilateRing

section DilateField

/-- Over a field, for `a ≠ 0` and `p.natDegree ≤ d`,
`(dilate d a p).eval x = a ^ d * p.eval (x / a)`. -/
theorem eval_dilate {K : Type*} [Field K] {d : ℕ} {p : K[X]} (hd : p.natDegree ≤ d)
    {a : K} (ha : a ≠ 0) (x : K) :
    (dilate d a p).eval x = a ^ d * p.eval (x / a) := by
  rw [dilate_def, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp hi
  rw [eval_mul, eval_C, eval_pow, eval_X, div_pow]
  have hpow : a ^ d = a ^ (d - i) * a ^ i := by rw [← pow_add, Nat.sub_add_cancel hid]
  rw [hpow]
  field_simp [pow_ne_zero i ha]

/-- For a monic splitting polynomial `p` of degree `d` over a field, dilating by `a` scales the
multiset of roots by `a` and preserves splitting. -/
theorem dilate_eq_prod_roots {K : Type*} [Field K] {d : ℕ} {p : K[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) (a : K) :
    dilate d a p = ((p.roots.map (a * ·)).map fun r ↦ X - C r).prod := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.card_map, hcard]
  have heq : (dilate d a p).natDegree ≤ d := natDegree_dilate_le d a p
  rw [eq_sum_signedCoeff heq]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp hi
  rw [signedCoeff_dilate d a p hid, signedCoeff_eq_esymm_roots hp hd hcard hid]
  have hes : (p.roots.map (a * ·)).esymm i = a ^ i * p.roots.esymm i := by
    rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
      ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht ↦ ?_)
    rw [Function.comp_apply]
    have hct : t.card = i := (Multiset.mem_powersetCard.mp ht).2
    have hprod : (t.map (a * ·)).prod = a ^ t.card * t.prod := by
      simpa using (Multiset.prod_map_mul (m := t) (f := fun _ ↦ a) (g := id))
    rw [hprod, hct]
  rw [hes, C_mul, C_pow, C_neg, C_1, mul_assoc]

theorem roots_dilate {K : Type*} [Field K] {d : ℕ} {p : K[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) (a : K) :
    (dilate d a p).roots = p.roots.map (a * ·) := by
  rw [dilate_eq_prod_roots hp hd hcard a, roots_multiset_prod_X_sub_C]

end DilateField

/-! ### 2. Finite free additive convolution -/

section FiniteFreeAddConvDef

variable {R : Type*} [Field R]

/-- The finite free additive convolution `p ⊞_d q` of two polynomials of degree at most `d`:
`(p ⊞_d q)(x) = ∑_{r=0}^d (-1)^r (∑_{i+j=r} ((d-i)!(d-j)!)/(d!(d-r)!) a_i^p a_j^q) x^{d-r}`. -/
def finiteFreeAddConv (d : ℕ) (p q : R[X]) : R[X] :=
  ∑ r ∈ range (d + 1),
    C ((-1 : R) ^ r *
      ∑ i ∈ range (r + 1),
        (((d - i)! * (d - (r - i))! : ℕ) : R) / ((d ! * (d - r)! : ℕ) : R) *
          signedCoeff d p i * signedCoeff d q (r - i)) * X ^ (d - r)

/-- Definitional unfolding of `Polynomial.finiteFreeAddConv`. -/
theorem finiteFreeAddConv_def (d : ℕ) (p q : R[X]) :
    finiteFreeAddConv d p q =
      ∑ r ∈ range (d + 1),
        C ((-1 : R) ^ r *
          ∑ i ∈ range (r + 1),
            (((d - i)! * (d - (r - i))! : ℕ) : R) / ((d ! * (d - r)! : ℕ) : R) *
              signedCoeff d p i * signedCoeff d q (r - i)) * X ^ (d - r) := rfl

theorem natDegree_finiteFreeAddConv_le (d : ℕ) (p q : R[X]) :
    (finiteFreeAddConv d p q).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
  rw [mem_range] at hr
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le d r)

/-- Signed reverse coefficient formula for `finiteFreeAddConv`. -/
@[simp]
theorem signedCoeff_finiteFreeAddConv (d : ℕ) (p q : R[X]) {r : ℕ} (hr : r ≤ d) :
    signedCoeff d (finiteFreeAddConv d p q) r =
      ∑ i ∈ range (r + 1),
        (((d - i)! * (d - (r - i))! : ℕ) : R) / ((d ! * (d - r)! : ℕ) : R) *
          signedCoeff d p i * signedCoeff d q (r - i) := by
  rw [signedCoeff_def, finiteFreeAddConv_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · rw [ite_eq_left rfl, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro s hs hne
    rw [mem_range] at hs
    exact ite_eq_right (by omega)
  · intro hnot
    exact absurd (mem_range.mpr (by omega)) hnot

/-- The finite free generating series
`G_p^d(s) = ∑_{i=0}^d ((-d)^i a_i^p / (d)_i) s^i` in `PowerSeries R`. -/
def finiteFreeGenSeries (d : ℕ) (p : R[X]) : PowerSeries R :=
  PowerSeries.mk fun i ↦
    if i ≤ d then (-(d : R)) ^ i * signedCoeff d p i / (d.descFactorial i : R) else 0

/-- Definitional unfolding of `Polynomial.finiteFreeGenSeries`. -/
theorem finiteFreeGenSeries_def (d : ℕ) (p : R[X]) :
    finiteFreeGenSeries d p =
      PowerSeries.mk fun i ↦
        if i ≤ d then (-(d : R)) ^ i * signedCoeff d p i / (d.descFactorial i : R) else 0 := rfl

@[simp, grind =]
theorem coeff_finiteFreeGenSeries (d : ℕ) (p : R[X]) (i : ℕ) :
    PowerSeries.coeff i (finiteFreeGenSeries d p) =
      if i ≤ d then (-(d : R)) ^ i * signedCoeff d p i / (d.descFactorial i : R) else 0 :=
  PowerSeries.coeff_mk _ _

theorem constantCoeff_finiteFreeGenSeries {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) : PowerSeries.constantCoeff (finiteFreeGenSeries d p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_finiteFreeGenSeries,
    ite_eq_left (Nat.zero_le d), pow_zero, one_mul, signedCoeff_zero_of_monic hp hd,
    Nat.descFactorial_zero, Nat.cast_one, div_one]

/-- Dilation acts on `finiteFreeGenSeries` by scaling the `i`-th coefficient by `a ^ i`. -/
theorem coeff_finiteFreeGenSeries_dilate (d : ℕ) (a : R) (p : R[X]) (i : ℕ) :
    PowerSeries.coeff i (finiteFreeGenSeries d (dilate d a p)) =
      a ^ i * PowerSeries.coeff i (finiteFreeGenSeries d p) := by
  simp only [coeff_finiteFreeGenSeries]
  split_ifs with hi
  · rw [signedCoeff_dilate d a p hi]; ring
  · rw [mul_zero]

/-- `finiteFreeGenSeries d (X ^ d) = 1`. -/
@[simp]
theorem finiteFreeGenSeries_X_pow (d : ℕ) : finiteFreeGenSeries d (X ^ d : R[X]) = 1 := by
  ext i
  rw [coeff_finiteFreeGenSeries, PowerSeries.coeff_one]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · rw [ite_eq_right hi0]
    split_ifs with hid
    · simp [signedCoeff_X_pow hid, hi0]
    · rfl

/-- The `n`-fold finite free additive convolution power `p^{⊞_d n}`, with `p^{⊞_d 0} = X^d`. -/
def finiteFreeAddConvPow (d : ℕ) (p : R[X]) : ℕ → R[X]
  | 0 => X ^ d
  | n + 1 => finiteFreeAddConv d (finiteFreeAddConvPow d p n) p

theorem finiteFreeAddConvPow_def (d : ℕ) (p : R[X]) (n : ℕ) :
    finiteFreeAddConvPow d p n = match n with
      | 0 => X ^ d
      | k + 1 => finiteFreeAddConv d (finiteFreeAddConvPow d p k) p := by
  cases n <;> rfl

@[simp, grind =]
theorem finiteFreeAddConvPow_zero (d : ℕ) (p : R[X]) :
    finiteFreeAddConvPow d p 0 = X ^ d := rfl

@[simp]
theorem finiteFreeAddConvPow_succ (d : ℕ) (p : R[X]) (n : ℕ) :
    finiteFreeAddConvPow d p (n + 1) = finiteFreeAddConv d (finiteFreeAddConvPow d p n) p := rfl

theorem natDegree_finiteFreeAddConvPow_le (d : ℕ) (p : R[X]) (n : ℕ) :
    (finiteFreeAddConvPow d p n).natDegree ≤ d := by
  cases n with
  | zero => exact natDegree_X_pow_le d
  | succ k => exact natDegree_finiteFreeAddConv_le d _ p

end FiniteFreeAddConvDef

section FiniteFreeAddConv

variable {R : Type*} [Field R] [CharZero R]

/-- The finite free additive convolution of two monic degree-`d` polynomials is monic. -/
theorem finiteFreeAddConv_monic {d : ℕ} {p q : R[X]} (hp : p.Monic) (hpd : p.natDegree = d)
    (hq : q.Monic) (hqd : q.natDegree = d) : (finiteFreeAddConv d p q).Monic := by
  have hc : (finiteFreeAddConv d p q).coeff d = 1 := by
    have h0 := signedCoeff_finiteFreeAddConv d p q (Nat.zero_le d)
    rw [signedCoeff_zero] at h0
    rw [h0, Finset.sum_range_one, Nat.sub_zero, Nat.sub_zero,
      signedCoeff_zero_of_monic hp hpd, signedCoeff_zero_of_monic hq hqd, mul_one, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero d)
      (Nat.factorial_ne_zero d)))
  have hdeg : (finiteFreeAddConv d p q).natDegree = d :=
    le_antisymm (natDegree_finiteFreeAddConv_le d p q)
      (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  rw [Monic, leadingCoeff, hdeg, hc]

/-- The finite free additive convolution of two monic degree-`d` polynomials has degree `d`. -/
theorem natDegree_finiteFreeAddConv {d : ℕ} {p q : R[X]} (hp : p.Monic) (hpd : p.natDegree = d)
    (hq : q.Monic) (hqd : q.natDegree = d) : (finiteFreeAddConv d p q).natDegree = d := by
  refine le_antisymm (natDegree_finiteFreeAddConv_le d p q) ?_
  refine le_natDegree_of_ne_zero ?_
  have h0 := signedCoeff_finiteFreeAddConv d p q (Nat.zero_le d)
  rw [signedCoeff_zero] at h0
  rw [h0, Finset.sum_range_one, Nat.sub_zero, Nat.sub_zero,
    signedCoeff_zero_of_monic hp hpd, signedCoeff_zero_of_monic hq hqd, mul_one, mul_one]
  rw [div_self (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero d)
    (Nat.factorial_ne_zero d)))]
  exact one_ne_zero

private lemma descFactorial_ne_zero_cast {d i : ℕ} (hi : i ≤ d) :
    (d.descFactorial i : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hi).ne'

private lemma descFactorial_mul_factorial_cast {d i : ℕ} (hi : i ≤ d) :
    (d.descFactorial i : R) * ((d - i)! : R) = (d ! : R) := by
  have h : (d - i)! * d.descFactorial i = d ! := Nat.factorial_mul_descFactorial hi
  have h' : d.descFactorial i * (d - i)! = d ! := by rwa [mul_comm]
  exact_mod_cast h'

/-- Fundamental multiplicative property of `finiteFreeGenSeries` modulo `s^{d+1}`:
for all `r ≤ d`, the `r`-th coefficient of `G_{p ⊞_d q}^d` equals that of `G_p^d * G_q^d`. -/
theorem coeff_finiteFreeGenSeries_finiteFreeAddConv (d : ℕ) (p q : R[X]) {r : ℕ} (hr : r ≤ d) :
    PowerSeries.coeff r (finiteFreeGenSeries d (finiteFreeAddConv d p q)) =
      PowerSeries.coeff r (finiteFreeGenSeries d p * finiteFreeGenSeries d q) := by
  rw [coeff_finiteFreeGenSeries, ite_eq_left hr, signedCoeff_finiteFreeAddConv d p q hr,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hir : i ≤ r := Nat.lt_succ_iff.mp hi
  have hid : i ≤ d := hir.trans hr
  have hj : r - i ≤ d := (Nat.sub_le r i).trans hr
  dsimp only
  rw [coeff_finiteFreeGenSeries, ite_eq_left hid, coeff_finiteFreeGenSeries, ite_eq_left hj]
  have hd_fac : (d ! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hdi_fac : ((d - i)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdj_fac : ((d - (r - i))! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdr_fac : ((d - r)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdesc_r : (d.descFactorial r : R) = (d ! : R) / ((d - r)! : R) :=
    eq_div_of_mul_eq hdr_fac (descFactorial_mul_factorial_cast hr)
  have hdesc_i : (d.descFactorial i : R) = (d ! : R) / ((d - i)! : R) :=
    eq_div_of_mul_eq hdi_fac (descFactorial_mul_factorial_cast hid)
  have hdesc_j : (d.descFactorial (r - i) : R) = (d ! : R) / ((d - (r - i))! : R) :=
    eq_div_of_mul_eq hdj_fac (descFactorial_mul_factorial_cast hj)
  have hpow : (-(d : R)) ^ r = (-(d : R)) ^ i * (-(d : R)) ^ (r - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hir]
  rw [hdesc_r, hdesc_i, hdesc_j, hpow]
  push_cast
  field_simp [hd_fac, hdi_fac, hdj_fac, hdr_fac]

/-- Two polynomials of degree at most `d` with matching `finiteFreeGenSeries` coefficients up to
degree `d` are equal. -/
private lemma eq_of_coeff_finiteFreeGenSeries_eq {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (h : ∀ i ≤ d,
      PowerSeries.coeff i (finiteFreeGenSeries d p) =
        PowerSeries.coeff i (finiteFreeGenSeries d q)) : p = q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 := h 0 le_rfl
    simp only [coeff_finiteFreeGenSeries, le_refl, ↓reduceIte, pow_zero, one_mul,
      signedCoeff_zero, Nat.descFactorial_zero, Nat.cast_one, div_one] at h0
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp),
      eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq), h0]
  · rw [eq_sum_signedCoeff hp, eq_sum_signedCoeff hq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp hi
    have hci := h i hid
    simp only [coeff_finiteFreeGenSeries, hid, ↓reduceIte] at hci
    have hden : (d.descFactorial i : R) ≠ 0 := descFactorial_ne_zero_cast hid
    have hpow : (-(d : R)) ^ i ≠ 0 :=
      pow_ne_zero i (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne'))
    have hs : signedCoeff d p i = signedCoeff d q i :=
      mul_left_cancel₀ hpow ((div_left_inj₀ hden).mp hci)
    rw [hs]

/-- Finite free additive convolution is commutative. -/
theorem finiteFreeAddConv_comm (d : ℕ) (p q : R[X]) :
    finiteFreeAddConv d p q = finiteFreeAddConv d q p := by
  refine eq_of_coeff_finiteFreeGenSeries_eq
    (natDegree_finiteFreeAddConv_le d p q) (natDegree_finiteFreeAddConv_le d q p) fun i hi ↦ ?_
  rw [coeff_finiteFreeGenSeries_finiteFreeAddConv d p q hi,
    coeff_finiteFreeGenSeries_finiteFreeAddConv d q p hi, mul_comm]

/-- Finite free additive convolution is associative. -/
theorem finiteFreeAddConv_assoc (d : ℕ) (p q r : R[X]) :
    finiteFreeAddConv d (finiteFreeAddConv d p q) r =
      finiteFreeAddConv d p (finiteFreeAddConv d q r) := by
  refine eq_of_coeff_finiteFreeGenSeries_eq
    (natDegree_finiteFreeAddConv_le d _ _) (natDegree_finiteFreeAddConv_le d _ _) fun k hk ↦ ?_
  rw [coeff_finiteFreeGenSeries_finiteFreeAddConv d _ _ hk,
    coeff_finiteFreeGenSeries_finiteFreeAddConv d _ _ hk]
  have h1 :
      PowerSeries.coeff k
          (finiteFreeGenSeries d (finiteFreeAddConv d p q) * finiteFreeGenSeries d r) =
        PowerSeries.coeff k ((finiteFreeGenSeries d p * finiteFreeGenSeries d q) *
          finiteFreeGenSeries d r) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hx : xy.1 ≤ d := (Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_right xy.1 xy.2).trans hk
    rw [coeff_finiteFreeGenSeries_finiteFreeAddConv d p q hx]
  have h2 :
      PowerSeries.coeff k
          (finiteFreeGenSeries d p * finiteFreeGenSeries d (finiteFreeAddConv d q r)) =
        PowerSeries.coeff k (finiteFreeGenSeries d p *
          (finiteFreeGenSeries d q * finiteFreeGenSeries d r)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hy : xy.2 ≤ d := (Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_left xy.2 xy.1).trans hk
    rw [coeff_finiteFreeGenSeries_finiteFreeAddConv d q r hy]
  rw [h1, h2, mul_assoc]

/-- `X ^ d` is a right identity for `finiteFreeAddConv d` on polynomials of degree at most `d`. -/
theorem finiteFreeAddConv_X_pow {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) :
    finiteFreeAddConv d p (X ^ d) = p := by
  refine eq_of_coeff_finiteFreeGenSeries_eq (natDegree_finiteFreeAddConv_le d p _) hp fun i hi ↦ ?_
  rw [coeff_finiteFreeGenSeries_finiteFreeAddConv d p (X ^ d) hi,
    finiteFreeGenSeries_X_pow, mul_one]

/-- `X ^ d` is a left identity for `finiteFreeAddConv d` on polynomials of degree at most `d`. -/
theorem X_pow_finiteFreeAddConv {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) :
    finiteFreeAddConv d (X ^ d) p = p := by
  rw [finiteFreeAddConv_comm, finiteFreeAddConv_X_pow hp]

/-- Dilation distributes over finite free additive convolution. -/
theorem dilate_finiteFreeAddConv (d : ℕ) (a : R) (p q : R[X]) :
    dilate d a (finiteFreeAddConv d p q) =
      finiteFreeAddConv d (dilate d a p) (dilate d a q) := by
  refine eq_of_coeff_finiteFreeGenSeries_eq
    (natDegree_dilate_le d a _) (natDegree_finiteFreeAddConv_le d _ _) fun r hr ↦ ?_
  rw [coeff_finiteFreeGenSeries_dilate, coeff_finiteFreeGenSeries_finiteFreeAddConv d p q hr,
    coeff_finiteFreeGenSeries_finiteFreeAddConv d _ _ hr,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xy hxy ↦ ?_
  rw [coeff_finiteFreeGenSeries_dilate, coeff_finiteFreeGenSeries_dilate,
    ← Finset.mem_antidiagonal.mp hxy, pow_add]
  ring

/-- Finite free additive convolution commutes with ring homomorphisms between characteristic-zero
fields. -/
theorem map_finiteFreeAddConv {S : Type*} [Field S] [CharZero S] (f : R →+* S) (d : ℕ)
    (p q : R[X]) :
    (finiteFreeAddConv d p q).map f = finiteFreeAddConv d (p.map f) (q.map f) := by
  rw [finiteFreeAddConv_def, finiteFreeAddConv_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X]
  congr 2
  rw [map_mul, map_pow, map_neg, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, map_div₀, signedCoeff_map, signedCoeff_map]
  simp

theorem finiteFreeAddConvPow_one {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) :
    finiteFreeAddConvPow d p 1 = p := by
  rw [finiteFreeAddConvPow_succ, finiteFreeAddConvPow_zero, X_pow_finiteFreeAddConv hp]

private lemma finiteFreeAddConvPow_monic_and_natDegree {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (n : ℕ) :
    (finiteFreeAddConvPow d p n).Monic ∧ (finiteFreeAddConvPow d p n).natDegree = d := by
  induction n with
  | zero => exact ⟨monic_X_pow d, natDegree_X_pow d⟩
  | succ k ih =>
    exact ⟨finiteFreeAddConv_monic ih.1 ih.2 hp hd, natDegree_finiteFreeAddConv ih.1 ih.2 hp hd⟩

theorem finiteFreeAddConvPow_monic {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (n : ℕ) : (finiteFreeAddConvPow d p n).Monic :=
  (finiteFreeAddConvPow_monic_and_natDegree hp hd n).1

theorem natDegree_finiteFreeAddConvPow {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (n : ℕ) : (finiteFreeAddConvPow d p n).natDegree = d :=
  (finiteFreeAddConvPow_monic_and_natDegree hp hd n).2

theorem finiteFreeAddConvPow_add {d : ℕ} {p : R[X]} (m n : ℕ) :
    finiteFreeAddConvPow d p (m + n) =
      finiteFreeAddConv d (finiteFreeAddConvPow d p m) (finiteFreeAddConvPow d p n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, finiteFreeAddConvPow_zero,
      finiteFreeAddConv_X_pow (natDegree_finiteFreeAddConvPow_le d p m)]
  | succ k ih =>
    rw [Nat.add_succ, finiteFreeAddConvPow_succ, finiteFreeAddConvPow_succ, ih,
      finiteFreeAddConv_assoc]

theorem dilate_finiteFreeAddConvPow (d : ℕ) (a : R) (p : R[X]) (n : ℕ) :
    dilate d a (finiteFreeAddConvPow d p n) = finiteFreeAddConvPow d (dilate d a p) n := by
  induction n with
  | zero =>
    ext k
    simp only [finiteFreeAddConvPow_zero, coeff_dilate, coeff_X_pow]
    by_cases hk : k = d
    · subst hk; simp
    · split_ifs <;> simp
  | succ k ih =>
    rw [finiteFreeAddConvPow_succ, finiteFreeAddConvPow_succ, dilate_finiteFreeAddConv, ih]

theorem map_finiteFreeAddConvPow {S : Type*} [Field S] [CharZero S] (f : R →+* S) (d : ℕ)
    (p : R[X]) (n : ℕ) :
    (finiteFreeAddConvPow d p n).map f = finiteFreeAddConvPow d (p.map f) n := by
  induction n with
  | zero => simp [finiteFreeAddConvPow_zero]
  | succ k ih =>
    rw [finiteFreeAddConvPow_succ, finiteFreeAddConvPow_succ, map_finiteFreeAddConv, ih]

theorem coeff_finiteFreeGenSeries_finiteFreeAddConvPow (d : ℕ) (p : R[X]) (n : ℕ) {r : ℕ}
    (hr : r ≤ d) :
    PowerSeries.coeff r (finiteFreeGenSeries d (finiteFreeAddConvPow d p n)) =
      PowerSeries.coeff r ((finiteFreeGenSeries d p) ^ n) := by
  induction n generalizing r with
  | zero => simp [finiteFreeAddConvPow_zero]
  | succ k ih =>
    rw [finiteFreeAddConvPow_succ, coeff_finiteFreeGenSeries_finiteFreeAddConv d _ p hr,
      pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hx : xy.1 ≤ d := (Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_right xy.1 xy.2).trans hr
    rw [ih hx]

/-! ### 4. Finite R-transform and finite free cumulants -/

/-- The formal power series `R_p^d(s) = -(1/d) · (d/ds) log(G_p^d(s))` whose first `d` coefficients
are the finite free cumulants `κ_1(p), …, κ_d(p)`. -/
def finiteFreeRTransformSeries (d : ℕ) (p : R[X]) : PowerSeries R :=
  (-(1 / (d : R))) • PowerSeries.derivative (PowerSeries.logOf (finiteFreeGenSeries d p))

/-- Definitional unfolding of `Polynomial.finiteFreeRTransformSeries`. -/
theorem finiteFreeRTransformSeries_def (d : ℕ) (p : R[X]) :
    finiteFreeRTransformSeries d p =
      (-(1 / (d : R))) • PowerSeries.derivative (PowerSeries.logOf (finiteFreeGenSeries d p)) := rfl

/-- The `k`-th finite free cumulant `κ_k(p)` of a degree-`d` polynomial `p` (`κ_0(p) = 0`, and
`κ_{j+1}(p) = [s^j] R_p^d(s)`). -/
def finiteFreeCumulant (d : ℕ) (p : R[X]) (k : ℕ) : R :=
  match k with
  | 0 => 0
  | j + 1 => PowerSeries.coeff j (finiteFreeRTransformSeries d p)

/-- Definitional unfolding of `Polynomial.finiteFreeCumulant`. -/
theorem finiteFreeCumulant_def (d : ℕ) (p : R[X]) (k : ℕ) :
    finiteFreeCumulant d p k =
      match k with
      | 0 => 0
      | j + 1 => PowerSeries.coeff j (finiteFreeRTransformSeries d p) := rfl

@[simp, grind =]
theorem finiteFreeCumulant_zero (d : ℕ) (p : R[X]) : finiteFreeCumulant d p 0 = 0 := rfl

theorem finiteFreeCumulant_succ (d : ℕ) (p : R[X]) (j : ℕ) :
    finiteFreeCumulant d p (j + 1) = PowerSeries.coeff j (finiteFreeRTransformSeries d p) := rfl

/-- The truncated finite `R`-transform `R̃_p^d(s) = ∑_{j=0}^{d-1} κ_{j+1}(p) s^j`. -/
def finiteFreeRTransform (d : ℕ) (p : R[X]) : R[X] :=
  ∑ j ∈ range d, C (finiteFreeCumulant d p (j + 1)) * X ^ j

theorem finiteFreeRTransform_def (d : ℕ) (p : R[X]) :
    finiteFreeRTransform d p = ∑ j ∈ range d, C (finiteFreeCumulant d p (j + 1)) * X ^ j := rfl

@[simp, grind =]
theorem coeff_finiteFreeRTransform (d : ℕ) (p : R[X]) (j : ℕ) :
    (finiteFreeRTransform d p).coeff j =
      if j < d then finiteFreeCumulant d p (j + 1) else 0 := by
  rw [finiteFreeRTransform_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hj : j < d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hne; exact ite_eq_right hne.symm
    · intro hnot; exact absurd (mem_range.mpr hj) hnot
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro i hi; rw [mem_range] at hi; exact ite_eq_right (by omega)

/-- Express `κ_k(p)` directly in terms of the `k`-th coefficient of `logOf (G_p^d)`. -/
theorem finiteFreeCumulant_eq_coeff_logOf (d : ℕ) (p : R[X]) {k : ℕ} (hk : 1 ≤ k) :
    finiteFreeCumulant d p k =
      -((k : R) / (d : R)) * PowerSeries.coeff k (PowerSeries.logOf (finiteFreeGenSeries d p)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [finiteFreeCumulant_succ, finiteFreeRTransformSeries_def, map_smul, smul_eq_mul,
    PowerSeries.coeff_derivative]
  push_cast
  ring

omit [CharZero R] in
private lemma hasSubst_sub_one_of_constantCoeff_eq_one {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) : PowerSeries.HasSubst (f - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])

private lemma derivative_logOf_mul {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.derivative (PowerSeries.logOf f) * f = PowerSeries.derivative f := by
  have hsub : PowerSeries.HasSubst (f - 1) := hasSubst_sub_one_of_constantCoeff_eq_one hf
  have h1 : PowerSeries.derivative (PowerSeries.logOf f) =
      (PowerSeries.derivative (PowerSeries.log R)).subst (f - 1) *
        PowerSeries.derivative (f - 1) := by
    rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst (hg := hsub)]
  have h2 : (PowerSeries.derivative (PowerSeries.log R)).subst (f - 1) * f = 1 := by
    have hmul := congrArg (fun g : PowerSeries R ↦ g.subst (f - 1))
      (PowerSeries.derivative_log_mul_one_add_X (A := R))
    have h1s : (1 : PowerSeries R).subst (f - 1) = 1 := by
      rw [← PowerSeries.coe_substAlgHom hsub, map_one]
    have hXs : (PowerSeries.X : PowerSeries R).subst (f - 1) = f - 1 :=
      PowerSeries.subst_X hsub
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub, h1s, hXs,
      add_sub_cancel] at hmul
    exact hmul
  rw [h1, map_sub, PowerSeries.derivative_one, sub_zero, mul_right_comm, h2, one_mul]

/-- The fundamental logarithmic-derivative recurrence for `finiteFreeRTransformSeries`:
`R_p^d(s) * G_p^d(s) = -(1/d) * (d/ds) G_p^d(s)` whenever `p` is monic of degree `d`. -/
theorem finiteFreeRTransformSeries_mul_genSeries {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) :
    finiteFreeRTransformSeries d p * finiteFreeGenSeries d p =
      (-(1 / (d : R))) • PowerSeries.derivative (finiteFreeGenSeries d p) := by
  rw [finiteFreeRTransformSeries_def, smul_mul_assoc,
    derivative_logOf_mul (constantCoeff_finiteFreeGenSeries hp hd)]

/-- Coefficient-level recurrence relating `κ_1, …, κ_k` and the coefficients of `G_p^d(s)`.
For monic `p` of degree `d` and any `j : ℕ`,
`∑_{i=0}^j κ_{i+1}(p) · [s^{j-i}] G_p^d = -(1/d) · (j + 1) · [s^{j+1}] G_p^d`. -/
theorem sum_finiteFreeCumulant_mul_coeff_genSeries {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (j : ℕ) :
    ∑ i ∈ range (j + 1),
        finiteFreeCumulant d p (i + 1) *
          PowerSeries.coeff (j - i) (finiteFreeGenSeries d p) =
      -((j + 1 : R) / (d : R)) * PowerSeries.coeff (j + 1) (finiteFreeGenSeries d p) := by
  have h := congrArg (PowerSeries.coeff j) (finiteFreeRTransformSeries_mul_genSeries hp hd)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_smul, smul_eq_mul, PowerSeries.coeff_derivative] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun i _ ↦ rfl
  · ring

/-- Congruence lemma: if `f, g : PowerSeries R` have `constantCoeff = 1` and agree on
coefficients `0, …, m`, then `derivative (logOf f)` and `derivative (logOf g)` agree on
coefficients `0, …, m - 1`. -/
private lemma coeff_derivative_logOf_eq_of_coeff_eq {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    {m : ℕ} (hfg : ∀ i ≤ m, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ j < m,
      PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.logOf f)) =
        PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.logOf g)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm
    have hmul_f := congrArg (PowerSeries.coeff j) (derivative_logOf_mul hf)
    have hmul_g := congrArg (PowerSeries.coeff j) (derivative_logOf_mul hg)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_derivative] at hmul_f hmul_g
    have hderiv_eq : PowerSeries.coeff (j + 1) f * (j + 1 : R) =
        PowerSeries.coeff (j + 1) g * (j + 1 : R) := by
      rw [hfg (j + 1) hjm]
    have hsum_eq :
        ∑ k ∈ range (j + 1),
            PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf f)) *
              PowerSeries.coeff (j - k) f =
          ∑ k ∈ range (j + 1),
            PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf g)) *
              PowerSeries.coeff (j - k) g :=
      hmul_f.trans (hderiv_eq.trans hmul_g.symm)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum_eq
    have hinit :
        ∑ k ∈ range j,
            PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf f)) *
              PowerSeries.coeff (j - k) f =
          ∑ k ∈ range j,
            PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf g)) *
              PowerSeries.coeff (j - k) g := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk
      rw [ih k hk (hk.trans hjm), hfg (j - k) (by omega)]
    rw [hinit, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, hg, mul_one, mul_one] at hsum_eq
    exact add_left_cancel hsum_eq

/-- Product rule for `derivative (logOf (f * g))`: if `constantCoeff f = constantCoeff g = 1`,
then `derivative (logOf (f * g)) = derivative (logOf f) + derivative (logOf g)`. -/
private lemma derivative_logOf_mul_series {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.derivative (PowerSeries.logOf (f * g)) =
      PowerSeries.derivative (PowerSeries.logOf f) +
        PowerSeries.derivative (PowerSeries.logOf g) := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hu : IsUnit (f * g) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hfg]; exact isUnit_one)
  refine hu.mul_right_cancel ?_
  rw [derivative_logOf_mul hfg, add_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : PowerSeries.derivative (PowerSeries.logOf f) * (f * g) =
      g * PowerSeries.derivative f := by
    rw [← mul_assoc, derivative_logOf_mul hf, mul_comm]
  have h2 : PowerSeries.derivative (PowerSeries.logOf g) * (f * g) =
      f * PowerSeries.derivative g := by
    rw [mul_comm f g, ← mul_assoc, derivative_logOf_mul hg, mul_comm]
  rw [h1, h2, add_comm]

/-- **Additivity of finite free cumulants**: for monic degree-`d` polynomials `p, q` and
`1 ≤ k ≤ d`, `κ_k(p ⊞_d q) = κ_k(p) + κ_k(q)`. -/
theorem finiteFreeCumulant_finiteFreeAddConv {d : ℕ} {p q : R[X]} (hp : p.Monic)
    (hpd : p.natDegree = d) (hq : q.Monic) (hqd : q.natDegree = d) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ d) :
    finiteFreeCumulant d (finiteFreeAddConv d p q) k =
      finiteFreeCumulant d p k + finiteFreeCumulant d q k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [finiteFreeCumulant_succ, finiteFreeCumulant_succ, finiteFreeCumulant_succ,
    finiteFreeRTransformSeries_def, finiteFreeRTransformSeries_def, finiteFreeRTransformSeries_def,
    map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_add]
  congr 1
  have hcp := constantCoeff_finiteFreeGenSeries hp hpd
  have hcq := constantCoeff_finiteFreeGenSeries hq hqd
  have hcpq := constantCoeff_finiteFreeGenSeries (finiteFreeAddConv_monic hp hpd hq hqd)
    (natDegree_finiteFreeAddConv hp hpd hq hqd)
  have hcmul : PowerSeries.constantCoeff (finiteFreeGenSeries d p * finiteFreeGenSeries d q) = 1 :=
    by simp [hcp, hcq]
  have hcong := coeff_derivative_logOf_eq_of_coeff_eq hcpq hcmul
    (fun i hi ↦ coeff_finiteFreeGenSeries_finiteFreeAddConv d p q hi) j (by omega)
  rw [hcong, derivative_logOf_mul_series hcp hcq, map_add]

/-- Finite free cumulants of `X ^ d` vanish for all `k`. -/
@[simp]
theorem finiteFreeCumulant_X_pow (d k : ℕ) : finiteFreeCumulant d (X ^ d : R[X]) k = 0 := by
  cases k with
  | zero => rfl
  | succ j =>
    rw [finiteFreeCumulant_succ, finiteFreeRTransformSeries_def, finiteFreeGenSeries_X_pow (R := R)]
    have hd1 : PowerSeries.derivative (PowerSeries.logOf (1 : PowerSeries R)) = 0 := by
      have h := derivative_logOf_mul (f := (1 : PowerSeries R)) (by simp)
      simpa using h
    rw [hd1, smul_zero, map_zero]

/-- **Iterated convolution power on finite free cumulants**: for monic degree-`d` polynomial `p`,
`n : ℕ`, and `1 ≤ k ≤ d`, `κ_k(p^{⊞_d n}) = n · κ_k(p)`. -/
theorem finiteFreeCumulant_finiteFreeAddConvPow {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    finiteFreeCumulant d (finiteFreeAddConvPow d p n) k = (n : R) * finiteFreeCumulant d p k := by
  induction n with
  | zero => simp [finiteFreeAddConvPow_zero]
  | succ m ih =>
    rw [finiteFreeAddConvPow_succ,
      finiteFreeCumulant_finiteFreeAddConv (finiteFreeAddConvPow_monic hp hd m)
        (natDegree_finiteFreeAddConvPow hp hd m) hp hd hk1 hkd, ih]
    push_cast; ring

/-- Scaling series coefficients by powers of `a` scales `derivative (logOf f)` at index `j`
by `a^{j+1}`. -/
private lemma coeff_derivative_logOf_rescale {f g : PowerSeries R} (a : R)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (hscale : ∀ i, PowerSeries.coeff i g = a ^ i * PowerSeries.coeff i f) :
    ∀ j,
      PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.logOf g)) =
        a ^ (j + 1) * PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.logOf f)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hmul_g := congrArg (PowerSeries.coeff j) (derivative_logOf_mul hg)
    have hmul_f := congrArg (PowerSeries.coeff j) (derivative_logOf_mul hf)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_derivative] at hmul_g hmul_f
    rw [hscale (j + 1), mul_assoc, ← hmul_f, Finset.mul_sum] at hmul_g
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hmul_g
    have hinit :
        ∑ k ∈ range j,
            PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf g)) *
              PowerSeries.coeff (j - k) g =
          ∑ k ∈ range j,
            a ^ (j + 1) * (PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf f)) *
              PowerSeries.coeff (j - k) f) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk
      rw [ih k hk, hscale (j - k)]
      have hexp : k + 1 + (j - k) = j + 1 := by omega
      calc
        a ^ (k + 1) * PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf f)) *
            (a ^ (j - k) * PowerSeries.coeff (j - k) f)
          = (a ^ (k + 1) * a ^ (j - k)) *
              (PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf f)) *
                PowerSeries.coeff (j - k) f) := by ring
        _ = a ^ (j + 1) * (PowerSeries.coeff k (PowerSeries.derivative (PowerSeries.logOf f)) *
              PowerSeries.coeff (j - k) f) := by rw [← pow_add, hexp]
    rw [hinit, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, hf, mul_one, mul_one] at hmul_g
    exact add_left_cancel hmul_g

/-- **Homogeneity of finite free cumulants**: for a monic degree-`d` polynomial `p`, any scalar `a`,
and any `k : ℕ`, `κ_k(D_a p) = a ^ k * κ_k(p)`. -/
theorem finiteFreeCumulant_dilate {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (a : R) (k : ℕ) :
    finiteFreeCumulant d (dilate d a p) k = a ^ k * finiteFreeCumulant d p k := by
  cases k with
  | zero => simp
  | succ j =>
    rw [finiteFreeCumulant_succ, finiteFreeCumulant_succ, finiteFreeRTransformSeries_def,
      finiteFreeRTransformSeries_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := coeff_derivative_logOf_rescale a
      (constantCoeff_finiteFreeGenSeries hp hd)
      (constantCoeff_finiteFreeGenSeries (dilate_monic hp hd a) (natDegree_dilate hp hd a))
      (coeff_finiteFreeGenSeries_dilate d a p) j
    rw [h1]; ring

/-- Functoriality of `finiteFreeGenSeries` under characteristic-zero field homomorphisms. -/
theorem map_finiteFreeGenSeries {S : Type*} [Field S] [CharZero S] (f : R →+* S) (d : ℕ)
    (p : R[X]) :
    PowerSeries.map f (finiteFreeGenSeries d p) = finiteFreeGenSeries d (p.map f) := by
  ext i
  rw [PowerSeries.coeff_map, coeff_finiteFreeGenSeries, coeff_finiteFreeGenSeries]
  split_ifs with hi
  · rw [map_div₀, map_mul, map_pow, map_neg, map_natCast, map_natCast, signedCoeff_map]
  · exact map_zero f

/-- Functoriality of `finiteFreeCumulant` under characteristic-zero field homomorphisms. -/
theorem finiteFreeCumulant_map {S : Type*} [Field S] [CharZero S] (f : R →+* S) {d : ℕ}
    {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d) (k : ℕ) :
    finiteFreeCumulant d (p.map f) k = f (finiteFreeCumulant d p k) := by
  cases k with
  | zero => simp
  | succ j =>
    have haux : ∀ m,
        PowerSeries.coeff m
            (PowerSeries.derivative (PowerSeries.logOf (finiteFreeGenSeries d (p.map f)))) =
          f (PowerSeries.coeff m
            (PowerSeries.derivative (PowerSeries.logOf (finiteFreeGenSeries d p)))) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have hp' : (p.map f).Monic := hp.map f
        have hd' : (p.map f).natDegree = d := by rw [hp.natDegree_map f, hd]
        have h1 := congrArg (PowerSeries.coeff m)
          (derivative_logOf_mul (constantCoeff_finiteFreeGenSeries hp' hd'))
        have h2 := congrArg (fun x ↦ f (PowerSeries.coeff m x))
          (derivative_logOf_mul (constantCoeff_finiteFreeGenSeries hp hd))
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          PowerSeries.coeff_derivative] at h1 h2
        rw [map_sum, map_mul, map_add, map_natCast, map_one] at h2
        have hc : ∀ i,
            PowerSeries.coeff i (finiteFreeGenSeries d (p.map f)) =
              f (PowerSeries.coeff i (finiteFreeGenSeries d p)) := fun i ↦ by
          rw [← map_finiteFreeGenSeries f d p, PowerSeries.coeff_map]
        rw [← hc (m + 1)] at h2
        have hsum :
            ∑ i ∈ range (m + 1),
                PowerSeries.coeff i
                  (PowerSeries.derivative (PowerSeries.logOf (finiteFreeGenSeries d (p.map f)))) *
                  PowerSeries.coeff (m - i) (finiteFreeGenSeries d (p.map f)) =
              ∑ i ∈ range (m + 1),
                f (PowerSeries.coeff i
                  (PowerSeries.derivative (PowerSeries.logOf (finiteFreeGenSeries d p)))) *
                  PowerSeries.coeff (m - i) (finiteFreeGenSeries d (p.map f)) := by
          rw [h1, ← h2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, hc (m - i)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
        have hinit :
            ∑ i ∈ range m,
                PowerSeries.coeff i
                  (PowerSeries.derivative (PowerSeries.logOf (finiteFreeGenSeries d (p.map f)))) *
                  PowerSeries.coeff (m - i) (finiteFreeGenSeries d (p.map f)) =
              ∑ i ∈ range m,
                f (PowerSeries.coeff i
                  (PowerSeries.derivative (PowerSeries.logOf (finiteFreeGenSeries d p)))) *
                  PowerSeries.coeff (m - i) (finiteFreeGenSeries d (p.map f)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ih i (mem_range.mp hi)]
        rw [hinit, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_finiteFreeGenSeries hp' hd', mul_one, mul_one] at hsum
        exact add_left_cancel hsum
    rw [finiteFreeCumulant_succ, finiteFreeCumulant_succ, finiteFreeRTransformSeries_def,
      finiteFreeRTransformSeries_def, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, map_mul, map_neg, map_div₀, map_one, map_natCast, haux j]

/-! ### 5. Explicit low-order cumulant formulas and concrete witness -/

omit [CharZero R] in
private lemma coeff_zero_finiteFreeGenSeries {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) : PowerSeries.coeff 0 (finiteFreeGenSeries d p) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_finiteFreeGenSeries hp hd

/-- First finite free cumulant: `κ_1(p) = a_1^p / d` for monic `p` of degree `d ≥ 1`. -/
theorem finiteFreeCumulant_one {d : ℕ} (hd1 : 1 ≤ d) {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) :
    finiteFreeCumulant d p 1 = signedCoeff d p 1 / (d : R) := by
  have h := sum_finiteFreeCumulant_mul_coeff_genSeries hp hd 0
  rw [Finset.sum_range_one, Nat.sub_self, coeff_zero_finiteFreeGenSeries hp hd, mul_one,
    zero_add, Nat.cast_zero, zero_add, coeff_finiteFreeGenSeries, ite_eq_left hd1, pow_one,
    Nat.descFactorial_one] at h
  have hdne : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [h]; field_simp [hdne]

/-- Second finite free cumulant: `κ_2(p) = (a_1^p)^2 / d - 2 a_2^p / (d - 1)` for monic `p` of
degree `d ≥ 2`. -/
theorem finiteFreeCumulant_two {d : ℕ} (hd2 : 2 ≤ d) {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) :
    finiteFreeCumulant d p 2 =
      (signedCoeff d p 1) ^ 2 / (d : R) - 2 * signedCoeff d p 2 / ((d : R) - 1) := by
  have hd1 : 1 ≤ d := by omega
  have h := sum_finiteFreeCumulant_mul_coeff_genSeries hp hd 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    coeff_zero_finiteFreeGenSeries hp hd, mul_one, zero_add, Nat.cast_one,
    show (1 : ℕ) + 1 = 2 by rfl, finiteFreeCumulant_one hd1 hp hd,
    coeff_finiteFreeGenSeries, ite_eq_left hd1, coeff_finiteFreeGenSeries, ite_eq_left hd2,
    pow_one, Nat.descFactorial_one] at h
  have hd_ne : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : R) - 1 ≠ 0 := by
    have : ((d - 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub hd1, Nat.cast_one] at this
  have hdesc2 : (d.descFactorial 2 : R) = (d : R) * ((d : R) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hd1,
      Nat.cast_one, mul_comm]
  rw [hdesc2] at h
  have h' : finiteFreeCumulant d p 2 =
      -((1 + 1 : R) / (d : R)) *
          ((-(d : R)) ^ 2 * signedCoeff d p 2 / ((d : R) * ((d : R) - 1))) -
        signedCoeff d p 1 / (d : R) * (-(d : R) * signedCoeff d p 1 / (d : R)) :=
    eq_sub_of_add_eq' h
  rw [h']
  field_simp [hd_ne, hd1_ne]
  ring

/-- Third finite free cumulant in terms of `a_1, a_2, a_3` for monic `p` of degree `d ≥ 3`. -/
theorem finiteFreeCumulant_three {d : ℕ} (hd3 : 3 ≤ d) {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) :
    finiteFreeCumulant d p 3 =
      (signedCoeff d p 1) ^ 3 / (d : R) -
        3 * signedCoeff d p 1 * signedCoeff d p 2 / ((d : R) - 1) +
        3 * (d : R) * signedCoeff d p 3 / (((d : R) - 1) * ((d : R) - 2)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have h := sum_finiteFreeCumulant_mul_coeff_genSeries hp hd 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
    Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, coeff_zero_finiteFreeGenSeries hp hd, mul_one,
    zero_add, show (1 : ℕ) + 1 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl,
    finiteFreeCumulant_one hd1 hp hd, finiteFreeCumulant_two hd2 hp hd,
    coeff_finiteFreeGenSeries, ite_eq_left hd2, coeff_finiteFreeGenSeries, ite_eq_left hd1,
    coeff_finiteFreeGenSeries, ite_eq_left hd3, pow_one, Nat.descFactorial_one] at h
  have hd_ne : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : R) - 1 ≠ 0 := by
    have : ((d - 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub hd1, Nat.cast_one] at this
  have hd2_ne : (d : R) - 2 ≠ 0 := by
    have : ((d - 2 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub hd2, Nat.cast_ofNat] at this
  have hdesc2 : (d.descFactorial 2 : R) = (d : R) * ((d : R) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hd1,
      Nat.cast_one, mul_comm]
  have hdesc3 : (d.descFactorial 3 : R) = (d : R) * ((d : R) - 1) * ((d : R) - 2) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, hdesc2, Nat.cast_sub hd2, Nat.cast_ofNat]
    ring
  rw [hdesc2, hdesc3] at h
  have h' := eq_sub_of_add_eq' h
  rw [h']
  push_cast
  field_simp [hd_ne, hd1_ne, hd2_ne]
  ring

/-- Non-degenerate concrete witness: for `p(X) = X^2 - 1/2 ∈ ℚ[X]` (degree `2`),
`κ_1(p) = 0` and `κ_2(p) = 1`. -/
theorem finiteFreeCumulant_quadratic_witness :
    finiteFreeCumulant 2 (X ^ 2 - C (1 / 2 : ℚ)) 1 = 0 ∧
      finiteFreeCumulant 2 (X ^ 2 - C (1 / 2 : ℚ)) 2 = 1 := by
  have hp : (X ^ 2 - C (1 / 2 : ℚ)).Monic :=
    monic_X_pow_sub (by simp [degree_C])
  have hd : (X ^ 2 - C (1 / 2 : ℚ)).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp)]
    simp
  have ha1 : signedCoeff 2 (X ^ 2 - C (1 / 2 : ℚ)) 1 = 0 := by
    simp [signedCoeff_def, coeff_X_pow]
  have ha2 : signedCoeff 2 (X ^ 2 - C (1 / 2 : ℚ)) 2 = -(1 / 2 : ℚ) := by
    simp [signedCoeff_def, coeff_X_pow]
  constructor
  · rw [finiteFreeCumulant_one (by decide) hp hd, ha1]; norm_num
  · rw [finiteFreeCumulant_two (by decide) hp hd, ha1, ha2]; norm_num

end FiniteFreeAddConv

end Polynomial

end
