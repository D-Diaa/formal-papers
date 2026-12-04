module

public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Reciprocal Polynomials, Vieta Divisibility, and Homogeneous Symmetric Polynomials

This module connects `PaperLib.Multiset.hsymm` and `Multiset.esymm` from
`PaperLib.RingTheory.MvPolynomial.CompleteSymmetric` to univariate polynomials `R[X]` via
`Polynomial.reflect`:

1. **Reciprocal polynomial generating relation**: for `P = C a₀ * (X_m.map (X - C ·)).prod` with
   `X_m.card = m`, the reciprocal polynomial `P.reflect m` viewed in `PowerSeries R` equals
   `PowerSeries.C a₀ * PowerSeries.mk (fun j ↦ (-1) ^ j * X_m.esymm j)`, and
   `((P.reflect m : R[X]) : PowerSeries R) * PowerSeries.mk (PaperLib.Multiset.hsymm X_m) =`
   `PowerSeries.C a₀`, with split-domain and field variants at `m = P.natDegree`.
2. **Formal-derivative formula**: over a field `F` of characteristic zero,
   `PaperLib.Multiset.hsymm P.roots n` for a nonzero split polynomial `P` is recovered from the
   `n`-th formal derivative at `0` of
   `∑ k ∈ Finset.Icc 1 n, (1 - C P.leadingCoeff⁻¹ * P.reflect P.natDegree) ^ k`.
3. **Generalized Vieta root-submultiset and divisibility characterization**: over any commutative
   ring `R`, divisibility of `P` (with `P.natDegree ≤ m`) by `Q = (J.map (X - C ·)).prod`
   (`J.card ≤ m`) and the explicit quotient expansion via `PaperLib.Multiset.hsymm J` are
   equivalent to vanishing of
   `c k = ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * PaperLib.Multiset.hsymm J (k - j)` for
   `m - J.card < k ≤ m`; over an integral domain with `P.roots.card = P.natDegree` (or
   `P.Splits`), this yields the 3-way `List.TFAE` equivalence with `J ≤ P.roots`.
4. **Coefficient-only monic divisibility criteria**: for any monic `Q : R[X]` of degree `n ≤ m`
   and `P : R[X]` with `P.natDegree ≤ m`, `Q ∣ P` is characterized directly in terms of the
   coefficients of `P` and `Q` in both ordered-composition and multinomial forms; counterexamples
   over `ℚ` and `ℤ` witness that monicity of `Q` cannot be dropped.
5. **Division of `X ^ (m + r)` and non-vanishing**: explicit quotient and remainder formulas for
   dividing `X ^ (m + r)` by `P = (X_m.map (X - C ·)).prod`, characterization of
   `P ∣ X ^ (m + r) - C s`, and non-divisibility of `X ^ (m + r)` whenever `X_m` has a nonzero
   element over an integral domain.
6. **Prescribed-coefficient monic multiple criterion**: characterization of monic degree-`N`
   multiples of `P` with prescribed coefficient set `D : Set R`.

## Main declarations

* `PaperLib.Polynomial.reflect_eq_C_mul_mk_neg_one_pow_mul_esymm`,
  `PaperLib.Polynomial.reflect_mul_mk_hsymm_eq_C`,
  `PaperLib.Polynomial.reflect_natDegree_eq_C_mul_mk_neg_one_pow_mul_esymm`,
  `PaperLib.Polynomial.reflect_natDegree_mul_mk_hsymm_eq_C`,
  `PaperLib.Polynomial.reflect_natDegree_eq_C_mul_mk_neg_one_pow_mul_esymm_of_splits`,
  `PaperLib.Polynomial.reflect_natDegree_mul_mk_hsymm_eq_C_of_splits`
* `PaperLib.Polynomial.hsymm_roots_eq_sum_coeff_pow_reflect`,
  `PaperLib.Polynomial.hsymm_roots_eq_eval_zero_iterate_derivative`
* `PaperLib.Polynomial.prod_X_sub_C_dvd_and_eq_iff`,
  `PaperLib.Polynomial.prod_X_sub_C_dvd_iff_forall_sum_coeff_mul_hsymm_eq_zero`,
  `PaperLib.Polynomial.submultiset_roots_tfae`,
  `PaperLib.Polynomial.submultiset_roots_tfae_of_splits`
* `PaperLib.Polynomial.dvd_iff_forall_composition_eq_zero`,
  `PaperLib.Polynomial.dvd_iff_forall_multinomial_eq_zero`
* `PaperLib.Polynomial.prod_X_sub_C_mul_hsymm_quot`,
  `PaperLib.Polynomial.prod_X_sub_C_dvd_X_pow_sub_C_iff`,
  `PaperLib.Polynomial.not_forall_sum_coeff_mul_hsymm_eq_zero_of_exists_ne_zero`
* `PaperLib.Polynomial.prod_X_sub_C_dvd_monic_iff`,
  `PaperLib.Polynomial.exists_monic_mul_prod_X_sub_C_coeff_mem_iff`,
  `PaperLib.Polynomial.exists_monic_mul_prod_X_sub_C_coeff_mem_iff_fin`,
  `PaperLib.Polynomial.exists_monic_mul_coeff_mem_iff_of_splits`

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
- S. Lang, *Algebra*, 3rd ed., Springer, 2002.
-/

public section

namespace PaperLib

namespace Polynomial

open _root_.Polynomial

section Reciprocal

variable {R : Type*} [CommRing R]

private lemma coeff_reflect_of_le (P : R[X]) {m j : ℕ} (hj : j ≤ m) :
    (P.reflect m).coeff j = P.coeff (m - j) := by
  rw [coeff_reflect, revAt_le hj]

private lemma coeff_reflect_eq_zero_of_lt {P : R[X]} {m j : ℕ} (hm : P.natDegree ≤ m)
    (hj : m < j) : (P.reflect m).coeff j = 0 := by
  rw [coeff_reflect, revAt_eq_self_of_lt hj]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hm hj)

private lemma natDegree_C_mul_prod_X_sub_C_le (a₀ : R) (X_m : Multiset R) :
    (C a₀ * (X_m.map fun x ↦ X - C x).prod).natDegree ≤ X_m.card := by
  nontriviality R
  calc
    (C a₀ * (X_m.map fun x ↦ X - C x).prod).natDegree
        ≤ (C a₀).natDegree + (X_m.map fun x ↦ X - C x).prod.natDegree := natDegree_mul_le
    _ = X_m.card := by rw [natDegree_C, zero_add, natDegree_multiset_prod_X_sub_C_eq_card]

/-- Reciprocal polynomial formula: if `P = C a₀ * (X_m.map (X - C ·)).prod` with `X_m.card = m`,
then `((P.reflect m : R[X]) : PowerSeries R)` equals
`PowerSeries.C a₀ * PowerSeries.mk (fun j ↦ (-1) ^ j * X_m.esymm j)`. -/
theorem reflect_eq_C_mul_mk_neg_one_pow_mul_esymm {P : R[X]} {a₀ : R} {X_m : Multiset R} {m : ℕ}
    (hP : P = C a₀ * (X_m.map fun x ↦ X - C x).prod) (hm : X_m.card = m) :
    ((P.reflect m : R[X]) : PowerSeries R) =
      PowerSeries.C a₀ * PowerSeries.mk (fun j ↦ (-1 : R) ^ j * X_m.esymm j) := by
  ext j
  rw [coeff_coe, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  by_cases hj : j ≤ m
  · rw [coeff_reflect_of_le P hj, hP, coeff_C_mul, Multiset.prod_X_sub_C_coeff _ (by omega)]
    rw [show X_m.card - (m - j) = j by omega]
  · have hlt : m < j := Nat.lt_of_not_le hj
    have hdeg : P.natDegree ≤ m := by
      rw [hP, ← hm]
      exact natDegree_C_mul_prod_X_sub_C_le a₀ X_m
    rw [coeff_reflect_eq_zero_of_lt hdeg hlt, Multiset.esymm_of_card_lt (by omega), mul_zero,
      mul_zero]

/-- Reciprocal generating identity: if `P = C a₀ * (X_m.map (X - C ·)).prod` with `X_m.card = m`,
then
`((P.reflect m : R[X]) : PowerSeries R) * PowerSeries.mk (PaperLib.Multiset.hsymm X_m) =`
`PowerSeries.C a₀`. -/
theorem reflect_mul_mk_hsymm_eq_C {P : R[X]} {a₀ : R} {X_m : Multiset R} {m : ℕ}
    (hP : P = C a₀ * (X_m.map fun x ↦ X - C x).prod) (hm : X_m.card = m) :
    ((P.reflect m : R[X]) : PowerSeries R) * PowerSeries.mk (PaperLib.Multiset.hsymm X_m) =
      PowerSeries.C a₀ := by
  rw [reflect_eq_C_mul_mk_neg_one_pow_mul_esymm hP hm, mul_assoc,
    mul_comm (PowerSeries.mk fun j ↦ (-1 : R) ^ j * X_m.esymm j),
    PaperLib.Multiset.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one, mul_one]

section IsDomain

variable [IsDomain R]

/-- Reciprocal polynomial formula for a polynomial over an integral domain with as many roots as
its degree. -/
theorem reflect_natDegree_eq_C_mul_mk_neg_one_pow_mul_esymm {P : R[X]}
    (hroots : P.roots.card = P.natDegree) :
    ((P.reflect P.natDegree : R[X]) : PowerSeries R) =
      PowerSeries.C P.leadingCoeff *
        PowerSeries.mk (fun j ↦ (-1 : R) ^ j * P.roots.esymm j) :=
  reflect_eq_C_mul_mk_neg_one_pow_mul_esymm
    (C_leadingCoeff_mul_prod_multiset_X_sub_C hroots).symm hroots

/-- Reciprocal generating identity for a polynomial over an integral domain with as many roots as
its degree. -/
theorem reflect_natDegree_mul_mk_hsymm_eq_C {P : R[X]}
    (hroots : P.roots.card = P.natDegree) :
    ((P.reflect P.natDegree : R[X]) : PowerSeries R) *
        PowerSeries.mk (PaperLib.Multiset.hsymm P.roots) =
      PowerSeries.C P.leadingCoeff :=
  reflect_mul_mk_hsymm_eq_C (C_leadingCoeff_mul_prod_multiset_X_sub_C hroots).symm hroots

/-- Reciprocal polynomial formula for a split polynomial over an integral domain. -/
theorem reflect_natDegree_eq_C_mul_mk_neg_one_pow_mul_esymm_of_splits {P : R[X]}
    (hsplit : P.Splits) :
    ((P.reflect P.natDegree : R[X]) : PowerSeries R) =
      PowerSeries.C P.leadingCoeff *
        PowerSeries.mk (fun j ↦ (-1 : R) ^ j * P.roots.esymm j) :=
  reflect_natDegree_eq_C_mul_mk_neg_one_pow_mul_esymm (splits_iff_card_roots.mp hsplit)

/-- Reciprocal generating identity for a split polynomial over an integral domain. -/
theorem reflect_natDegree_mul_mk_hsymm_eq_C_of_splits {P : R[X]} (hsplit : P.Splits) :
    ((P.reflect P.natDegree : R[X]) : PowerSeries R) *
        PowerSeries.mk (PaperLib.Multiset.hsymm P.roots) =
      PowerSeries.C P.leadingCoeff :=
  reflect_natDegree_mul_mk_hsymm_eq_C (splits_iff_card_roots.mp hsplit)

end IsDomain

end Reciprocal

section GeometricHelpers

variable {R : Type*} [CommRing R]

private lemma coeff_pow_eq_zero_of_coeff_zero {F : PowerSeries R} (hF : F.coeff 0 = 0) :
    ∀ {k n : ℕ}, n < k → (F ^ k).coeff n = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    intro n hn
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
    · rw [h0, hF, zero_mul]
    · rw [ih (by omega), mul_zero]

private lemma one_sub_mul_mk_sum_pow_eq_one {F : PowerSeries R} (hF : F.coeff 0 = 0) :
    (1 - F) * PowerSeries.mk (fun k ↦ ∑ l ∈ Finset.range (k + 1), (F ^ l).coeff k) = 1 := by
  set H : PowerSeries R := PowerSeries.mk (fun k ↦ ∑ l ∈ Finset.range (k + 1), (F ^ l).coeff k)
  have hgeom : ∀ k : ℕ, (1 - F) * ∑ l ∈ Finset.range k, F ^ l = 1 - F ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  ext n
  rw [PowerSeries.coeff_mul]
  have hmatch : ∀ p ∈ Finset.antidiagonal n,
      (1 - F).coeff p.1 * H.coeff p.2 =
        (1 - F).coeff p.1 * (∑ l ∈ Finset.range (n + 1), F ^ l).coeff p.2 := by
    intro p hp
    have hp_le : p.2 ≤ n := (Finset.mem_antidiagonal.mp hp).symm ▸ Nat.le_add_left p.2 p.1
    congr 1
    rw [PowerSeries.coeff_mk, _root_.map_sum]
    have hsplit : Finset.range (n + 1) =
        Finset.range (p.2 + 1) ∪ Finset.Ico (p.2 + 1) (n + 1) := by
      ext l
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.mpr (by intro a ha b hb; simp_all; omega))]
    have hzero : ∑ l ∈ Finset.Ico (p.2 + 1) (n + 1), (F ^ l).coeff p.2 = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      exact coeff_pow_eq_zero_of_coeff_zero hF (Finset.mem_Ico.mp hl).1
    rw [hzero, add_zero]
  rw [Finset.sum_congr rfl hmatch, ← PowerSeries.coeff_mul, hgeom (n + 1), _root_.map_sub,
    coeff_pow_eq_zero_of_coeff_zero hF (Nat.lt_succ_self n), sub_zero]

private lemma coeff_eq_sum_range_pow_of_one_sub_mul {F H : PowerSeries R}
    (hF : F.coeff 0 = 0) (hFH : (1 - F) * H = 1) (n : ℕ) :
    H.coeff n = ∑ k ∈ Finset.range (n + 1), (F ^ k).coeff n := by
  set G : PowerSeries R := PowerSeries.mk (fun k ↦ ∑ l ∈ Finset.range (k + 1), (F ^ l).coeff k)
  have hGH : G = H := by
    calc
      G = G * ((1 - F) * H) := by rw [hFH, mul_one]
      _ = ((1 - F) * G) * H := by rw [← mul_assoc, mul_comm G (1 - F)]
      _ = H := by rw [one_sub_mul_mk_sum_pow_eq_one hF, one_mul]
  rw [← hGH, PowerSeries.coeff_mk]

end GeometricHelpers

section FormalDerivative

/-- Power-series Taylor expansion for `PaperLib.Multiset.hsymm P.roots n` of a nonzero split
polynomial `P` over a field `F` (`1 ≤ n`). -/
theorem hsymm_roots_eq_sum_coeff_pow_reflect {F : Type*} [Field F]
    {P : F[X]} (hsplit : P.Splits) (hP : P ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Multiset.hsymm P.roots n =
      ∑ k ∈ Finset.Icc 1 n,
        (((1 : PowerSeries F) -
          PowerSeries.C P.leadingCoeff⁻¹ *
            (P.reflect P.natDegree : PowerSeries F)) ^ k).coeff n := by
  set a₀ : F := P.leadingCoeff
  set m : ℕ := P.natDegree
  set G : PowerSeries F := (1 : PowerSeries F) - PowerSeries.C a₀⁻¹ * (P.reflect m : PowerSeries F)
  have ha₀ : a₀ ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hG0 : G.coeff 0 = 0 := by
    simp [G, a₀, m, coeff_reflect, ha₀]
  have hmul : (1 - G) * PowerSeries.mk (PaperLib.Multiset.hsymm P.roots) = 1 := by
    have hsub : 1 - G = PowerSeries.C a₀⁻¹ * (P.reflect m : PowerSeries F) := by simp [G]
    rw [hsub, mul_assoc, reflect_natDegree_mul_mk_hsymm_eq_C_of_splits hsplit,
      ← _root_.map_mul, inv_mul_cancel₀ ha₀, _root_.map_one]
  have hcoeff := coeff_eq_sum_range_pow_of_one_sub_mul hG0 hmul n
  rw [PowerSeries.coeff_mk] at hcoeff
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero, PowerSeries.coeff_one,
    ite_eq_right (by omega), zero_add] at hcoeff
  exact hcoeff

private lemma powerSeries_iterate_derivative_coe {R : Type*} [CommRing R] (f : R[X]) :
    ∀ n : ℕ, (PowerSeries.derivative^[n]) (f : PowerSeries R) =
      (((derivative (R := R))^[n] f : R[X]) : PowerSeries R)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      powerSeries_iterate_derivative_coe f n, PowerSeries.derivative_coe]

/-- Formal-derivative formula for `PaperLib.Multiset.hsymm P.roots n` of a nonzero split
polynomial `P` over a field `F` of characteristic zero (`1 ≤ n`). -/
theorem hsymm_roots_eq_eval_zero_iterate_derivative {F : Type*} [Field F] [CharZero F]
    {P : F[X]} (hsplit : P.Splits) (hP : P ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Multiset.hsymm P.roots n =
      (Nat.factorial n : F)⁻¹ *
        ((derivative (R := F))^[n] (∑ k ∈ Finset.Icc 1 n,
          (1 - C P.leadingCoeff⁻¹ * P.reflect P.natDegree) ^ k)).eval 0 := by
  let Q : F[X] := ∑ k ∈ Finset.Icc 1 n, (1 - C P.leadingCoeff⁻¹ * P.reflect P.natDegree) ^ k
  have hQ_coe : (Q : PowerSeries F) =
      ∑ k ∈ Finset.Icc 1 n,
        ((1 : PowerSeries F) -
          PowerSeries.C P.leadingCoeff⁻¹ * (P.reflect P.natDegree : PowerSeries F)) ^ k := by
    ext r
    rw [coeff_coe, finsetSum_coeff, _root_.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← coeff_coe, coe_pow, coe_sub, coe_one, coe_mul, coe_C]
  have hhsymm : PaperLib.Multiset.hsymm P.roots n = Q.coeff n := by
    rw [hsymm_roots_eq_sum_coeff_pow_reflect hsplit hP hn, ← coeff_coe, hQ_coe, _root_.map_sum]
  have hderiv := PowerSeries.constantCoeff_iterate_derivative (Q : PowerSeries F) n
  rw [powerSeries_iterate_derivative_coe, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_coe, coeff_coe, coeff_zero_eq_eval_zero] at hderiv
  have hfac : (Nat.factorial n : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hhsymm, eq_inv_mul_iff_mul_eq₀ hfac]; exact hderiv.symm

end FormalDerivative

section VietaDivisibility

variable {R : Type*} [CommRing R]

private lemma reflect_mul_hsymm_coeff_eq_of_le {P : R[X]} {m : ℕ} {J : Multiset R}
    {k : ℕ} (hk : k ≤ m) :
    (((P.reflect m : R[X]) : PowerSeries R) *
        PowerSeries.mk (PaperLib.Multiset.hsymm J)).coeff k =
      ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * PaperLib.Multiset.hsymm J (k - j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := by rw [Finset.mem_range] at hj; omega
  rw [coeff_coe, coeff_reflect_of_le P hj_le, PowerSeries.coeff_mk]

private lemma dvd_iff_forall_reflect_mul_coeff_eq_zero {P Q : R[X]} {m n : ℕ}
    (hm : P.natDegree ≤ m) (hQ : Q.Monic) (hn : Q.natDegree = n) (hnm : n ≤ m)
    (H : PowerSeries R) (hQH : (Q.reflect n : PowerSeries R) * H = 1) :
    let R_series : PowerSeries R := (P.reflect m : PowerSeries R) * H
    (Q ∣ P ∧ P = Q * ∑ k ∈ Finset.range (m - n + 1),
        C (R_series.coeff k) * X ^ (m - n - k)) ↔
      ∀ k ∈ Finset.Icc (m - n + 1) m, R_series.coeff k = 0 := by
  intro R_series
  have hQR : (Q.reflect n : PowerSeries R) * R_series = (P.reflect m : PowerSeries R) := by
    dsimp only [R_series]
    rw [mul_left_comm, hQH, mul_one]
  constructor
  · rintro ⟨_, hPQ⟩ k hk
    rw [Finset.mem_Icc] at hk
    set S : R[X] := ∑ j ∈ Finset.range (m - n + 1), C (R_series.coeff j) * X ^ (m - n - j)
    have hSdeg : S.natDegree ≤ m - n :=
      natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    have href : P.reflect m = Q.reflect n * S.reflect (m - n) := by
      conv_lhs => rw [hPQ, show m = n + (m - n) from by omega, reflect_mul Q S hn.le hSdeg]
    have hRS : R_series = (S.reflect (m - n) : PowerSeries R) := by
      dsimp only [R_series]
      rw [href, coe_mul, mul_right_comm, hQH, one_mul]
    rw [hRS, coeff_coe]
    exact coeff_reflect_eq_zero_of_lt hSdeg (by omega)
  · intro hvanish
    have hzero_gt : ∀ k : ℕ, m - n < k → R_series.coeff k = 0 := by
      intro k hk
      by_cases hkm : k ≤ m
      · exact hvanish k (Finset.mem_Icc.mpr ⟨by omega, hkm⟩)
      · have hgt : m < k := Nat.lt_of_not_le hkm
        clear hkm
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          have hP0 : (P.reflect m).coeff k = 0 := coeff_reflect_eq_zero_of_lt hm hgt
          have hcoeff := congrArg (PowerSeries.coeff k) hQR
          rw [coeff_coe, hP0, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
          have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hrange, Finset.sum_insert (by simp)] at hcoeff
          dsimp only at hcoeff
          rw [tsub_zero, coeff_coe, coeff_reflect_of_le Q (Nat.zero_le n), tsub_zero, ← hn,
            hQ.coeff_natDegree, one_mul, hn] at hcoeff
          have htail : ∑ j ∈ Finset.Icc 1 k,
              ((Q.reflect n : R[X]) : PowerSeries R).coeff j * R_series.coeff (k - j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [coeff_coe]
            by_cases hjn : j ≤ n
            · have hval : R_series.coeff (k - j) = 0 := by
                by_cases hle : k - j ≤ m
                · exact hvanish (k - j) (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
                · exact ih (k - j) (by omega) (by omega) (Nat.lt_of_not_le hle)
              rw [hval, mul_zero]
            · rw [coeff_reflect_eq_zero_of_lt hn.le (Nat.lt_of_not_le hjn), zero_mul]
          rw [htail, add_zero] at hcoeff
          exact hcoeff
    set S : R[X] := ∑ j ∈ Finset.range (m - n + 1), C (R_series.coeff j) * X ^ (m - n - j)
    have hSdeg : S.natDegree ≤ m - n :=
      natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    have hRS : R_series = (S.reflect (m - n) : PowerSeries R) := by
      ext k
      rw [coeff_coe]
      by_cases hk : k ≤ m - n
      · rw [coeff_reflect_of_le S hk]
        simp only [S, finsetSum_coeff, coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single k]
        · rw [ite_eq_left rfl]
        · intro j hj hne
          rw [Finset.mem_range] at hj
          rw [ite_eq_right (fun heq ↦ hne (by omega))]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · have hgt : m - n < k := Nat.lt_of_not_le hk
        rw [hzero_gt k hgt, coeff_reflect_eq_zero_of_lt hSdeg hgt]
    have href : P.reflect m = Q.reflect n * S.reflect (m - n) := by
      rw [← coe_inj, coe_mul, ← hRS, hQR]
    have hPQ : P = Q * S := by
      have href2 : P.reflect m = (Q * S).reflect m := by
        rw [href]
        conv_rhs => rw [show m = n + (m - n) from by omega, reflect_mul Q S hn.le hSdeg]
      simpa only [reflect_reflect] using congrArg (reflect m) href2
    exact ⟨⟨S, hPQ⟩, hPQ⟩

private lemma dvd_iff_forall_reflect_mul_coeff_eq_zero' {P Q : R[X]} {m n : ℕ}
    (hm : P.natDegree ≤ m) (hQ : Q.Monic) (hn : Q.natDegree = n) (hnm : n ≤ m)
    (H : PowerSeries R) (hQH : (Q.reflect n : PowerSeries R) * H = 1) :
    Q ∣ P ↔
      ∀ k ∈ Finset.Icc (m - n + 1) m, ((P.reflect m : PowerSeries R) * H).coeff k = 0 := by
  have hiff := dvd_iff_forall_reflect_mul_coeff_eq_zero hm hQ hn hnm H hQH
  dsimp only at hiff
  constructor
  · rintro ⟨T, rfl⟩ k hk
    have hTdeg : T.natDegree ≤ m - n := by
      by_cases hT : T = 0
      · simp [hT]
      · have hmul : (Q * T).natDegree = Q.natDegree + T.natDegree := hQ.natDegree_mul' hT
        omega
    have href : (Q * T).reflect m = Q.reflect n * T.reflect (m - n) := by
      conv_lhs => rw [show m = n + (m - n) from by omega, reflect_mul Q T hn.le hTdeg]
    have hRS : (((Q * T).reflect m : R[X]) : PowerSeries R) * H =
        (T.reflect (m - n) : PowerSeries R) := by
      rw [href, coe_mul, mul_right_comm, hQH, one_mul]
    rw [hRS, coeff_coe]
    exact coeff_reflect_eq_zero_of_lt hTdeg (by rw [Finset.mem_Icc] at hk; omega)
  · intro h
    exact (hiff.mpr h).1

/-- Algebraic equivalence `(b) ↔ (c)` of the generalized Vieta divisibility characterization over
any commutative ring `R`. -/
theorem prod_X_sub_C_dvd_and_eq_iff {P : R[X]} {m : ℕ} (hm : P.natDegree ≤ m)
    {J : Multiset R} (hJm : J.card ≤ m) :
    let Q : R[X] := (J.map fun w ↦ X - C w).prod
    let c : ℕ → R := fun k ↦
      ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * PaperLib.Multiset.hsymm J (k - j)
    (Q ∣ P ∧ P = Q * ∑ k ∈ Finset.range (m - J.card + 1), C (c k) * X ^ (m - J.card - k)) ↔
      ∀ k ∈ Finset.Icc (m - J.card + 1) m, c k = 0 := by
  intro Q c
  nontriviality R
  have hQ : Q.Monic := monic_multisetProd_X_sub_C J
  have hn : Q.natDegree = J.card := natDegree_multiset_prod_X_sub_C_eq_card J
  have hQH : ((Q.reflect J.card : R[X]) : PowerSeries R) *
      PowerSeries.mk (PaperLib.Multiset.hsymm J) = 1 := by
    simpa only [map_one] using
      reflect_mul_mk_hsymm_eq_C (P := Q) (a₀ := 1) (X_m := J) (m := J.card)
        (by rw [C_1, one_mul]) rfl
  have hiff := dvd_iff_forall_reflect_mul_coeff_eq_zero hm hQ hn hJm
    (PowerSeries.mk (PaperLib.Multiset.hsymm J)) hQH
  dsimp only at hiff
  have hsum :
      ∑ k ∈ Finset.range (m - J.card + 1),
        C ((((P.reflect m : R[X]) : PowerSeries R) *
            PowerSeries.mk (PaperLib.Multiset.hsymm J)).coeff k) *
          X ^ (m - J.card - k) =
      ∑ k ∈ Finset.range (m - J.card + 1), C (c k) * X ^ (m - J.card - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [reflect_mul_hsymm_coeff_eq_of_le (by rw [Finset.mem_range] at hk; omega)]
  rw [hsum] at hiff
  refine hiff.trans ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · dsimp only [c]
    rw [← reflect_mul_hsymm_coeff_eq_of_le (Finset.mem_Icc.mp hk).2]
    exact h k hk
  · rw [reflect_mul_hsymm_coeff_eq_of_le (Finset.mem_Icc.mp hk).2]
    exact h k hk

/-- Pure divisibility form of the generalized Vieta criterion over any commutative ring `R`. -/
theorem prod_X_sub_C_dvd_iff_forall_sum_coeff_mul_hsymm_eq_zero {P : R[X]} {m : ℕ}
    (hm : P.natDegree ≤ m) {J : Multiset R} (hJm : J.card ≤ m) :
    (J.map fun w ↦ X - C w).prod ∣ P ↔
      ∀ k ∈ Finset.Icc (m - J.card + 1) m,
        ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * PaperLib.Multiset.hsymm J (k - j) = 0 := by
  nontriviality R
  set Q : R[X] := (J.map fun w ↦ X - C w).prod
  have hQ : Q.Monic := monic_multisetProd_X_sub_C J
  have hn : Q.natDegree = J.card := natDegree_multiset_prod_X_sub_C_eq_card J
  have hQH : ((Q.reflect J.card : R[X]) : PowerSeries R) *
      PowerSeries.mk (PaperLib.Multiset.hsymm J) = 1 := by
    simpa only [map_one] using
      reflect_mul_mk_hsymm_eq_C (P := Q) (a₀ := 1) (X_m := J) (m := J.card)
        (by rw [C_1, one_mul]) rfl
  rw [dvd_iff_forall_reflect_mul_coeff_eq_zero' hm hQ hn hJm
    (PowerSeries.mk (PaperLib.Multiset.hsymm J)) hQH]
  refine forall₂_congr fun k hk ↦ ?_
  rw [reflect_mul_hsymm_coeff_eq_of_le (Finset.mem_Icc.mp hk).2]

section IsDomain

variable [IsDomain R]

/-- **Generalized Vieta characterization of root submultisets**: over an integral domain `R`, if
`P : R[X]` has degree `m` and `P.roots.card = m`, then for any multiset `J` with `J.card ≤ m`,
the following are equivalent:
1. `J ≤ P.roots`;
2. `Q = (J.map (X - C ·)).prod` divides `P` with explicit `hsymm`-quotient;
3. `∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * PaperLib.Multiset.hsymm J (k - j) = 0` for
   `m - J.card < k ≤ m`. -/
theorem submultiset_roots_tfae {P : R[X]} {m : ℕ} (hm : P.natDegree = m)
    (hroots : P.roots.card = m) {J : Multiset R} (hJm : J.card ≤ m) :
    let Q : R[X] := (J.map fun w ↦ X - C w).prod
    let c : ℕ → R := fun k ↦
      ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * PaperLib.Multiset.hsymm J (k - j)
    [ J ≤ P.roots,
      Q ∣ P ∧ P = Q * ∑ k ∈ Finset.range (m - J.card + 1), C (c k) * X ^ (m - J.card - k),
      ∀ k ∈ Finset.Icc (m - J.card + 1) m, c k = 0 ].TFAE := by
  intro Q c
  have hbc := prod_X_sub_C_dvd_and_eq_iff hm.le hJm
  dsimp only at hbc
  have hab : J ≤ P.roots ↔
      Q ∣ P ∧ P = Q * ∑ k ∈ Finset.range (m - J.card + 1), C (c k) * X ^ (m - J.card - k) := by
    by_cases hP : P = 0
    · subst hP
      have hm0 : m = 0 := by simpa using hm.symm
      subst hm0
      have hJ0 : J = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJm)
      subst hJ0
      simp [Q, c]
    · constructor
      · intro hJ
        have hdvd : Q ∣ P := (Multiset.prod_X_sub_C_dvd_iff_le_roots hP J).mpr hJ
        exact hbc.mpr ((prod_X_sub_C_dvd_iff_forall_sum_coeff_mul_hsymm_eq_zero hm.le hJm).mp hdvd)
      · rintro ⟨hdvd, _⟩
        exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hP J).mp hdvd
  tfae_have 1 ↔ 2 := hab
  tfae_have 2 ↔ 3 := hbc
  tfae_finish

/-- Split-polynomial version of `PaperLib.Polynomial.submultiset_roots_tfae`. -/
theorem submultiset_roots_tfae_of_splits {P : R[X]} {m : ℕ} (hm : P.natDegree = m)
    (hsplit : P.Splits) {J : Multiset R} (hJm : J.card ≤ m) :
    let Q : R[X] := (J.map fun w ↦ X - C w).prod
    let c : ℕ → R := fun k ↦
      ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * PaperLib.Multiset.hsymm J (k - j)
    [ J ≤ P.roots,
      Q ∣ P ∧ P = Q * ∑ k ∈ Finset.range (m - J.card + 1), C (c k) * X ^ (m - J.card - k),
      ∀ k ∈ Finset.Icc (m - J.card + 1) m, c k = 0 ].TFAE :=
  submultiset_roots_tfae hm ((splits_iff_card_roots.mp hsplit).trans hm) hJm

end IsDomain

end VietaDivisibility

section MonicDivisibility

variable {R : Type*} [CommRing R]

private lemma sum_range_reflect_mul (f g : ℕ → R) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), f j * g (k - j) =
      ∑ s ∈ Finset.range (k + 1), f (k - s) * g s := by
  rw [← Finset.sum_range_reflect (fun s ↦ f (k - s) * g s) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]

private lemma one_sub_reflect_eq_sum (Q : R[X]) {n : ℕ} (hQ : Q.Monic) (hn : Q.natDegree = n) :
    1 - (Q.reflect n : PowerSeries R) =
      ∑ j : Fin n, PowerSeries.C (-Q.coeff (n - (j.1 + 1))) * PowerSeries.X ^ (j.1 + 1) := by
  ext r
  rw [_root_.map_sub, PowerSeries.coeff_one, coeff_coe, _root_.map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  cases r with
  | zero =>
    rw [ite_eq_left rfl, coeff_reflect_of_le Q (Nat.zero_le n), tsub_zero, ← hn,
      hQ.coeff_natDegree, sub_self]
    exact (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (Nat.succ_ne_zero j.1).symm).symm
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero r), zero_sub]
    by_cases hr : r < n
    · rw [Finset.sum_eq_single ⟨r, hr⟩]
      · rw [ite_eq_left rfl, coeff_reflect_of_le Q (by omega)]
      · intro j _ hj; rw [ite_eq_right]; intro heq; exact hj (Fin.ext (Nat.succ.inj heq).symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [coeff_reflect_eq_zero_of_lt hn.le (by omega), neg_zero]
      exact (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.2; omega)).symm

private lemma coeff_one_sub_reflect_pos (Q : R[X]) {n r : ℕ} (hn : Q.natDegree = n)
    (hr : 1 ≤ r) :
    (1 - (Q.reflect n : PowerSeries R)).coeff r =
      if r ≤ n then -Q.coeff (n - r) else 0 := by
  rw [_root_.map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), zero_sub, coeff_coe]
  split_ifs with hrn
  · rw [coeff_reflect_of_le Q hrn]
  · rw [coeff_reflect_eq_zero_of_lt hn.le (Nat.lt_of_not_le hrn), neg_zero]

private lemma coeff_one_sub_reflect_zero (Q : R[X]) {n : ℕ} (hQ : Q.Monic) (hn : Q.natDegree = n) :
    (1 - (Q.reflect n : PowerSeries R)).coeff 0 = 0 := by
  rw [_root_.map_sub, PowerSeries.coeff_one, ite_eq_left rfl, coeff_coe,
    coeff_reflect_of_le Q (Nat.zero_le n), tsub_zero, ← hn, hQ.coeff_natDegree, sub_self]

private lemma coeff_reflect_mul_inv_eq_double_sum (P : R[X]) {F : PowerSeries R}
    (hF0 : F.coeff 0 = 0) {m k : ℕ} (hkm : k ≤ m) :
    let H : PowerSeries R := PowerSeries.mk (fun r ↦ ∑ l ∈ Finset.range (r + 1), (F ^ l).coeff r)
    ((P.reflect m : PowerSeries R) * H).coeff k =
      ∑ l ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * (F ^ l).coeff (k - j) := by
  intro H
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ j ∈ Finset.range (k + 1),
      ((P.reflect m : R[X]) : PowerSeries R).coeff j * H.coeff (k - j) =
        ∑ l ∈ Finset.range (k + 1), P.coeff (m - j) * (F ^ l).coeff (k - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeff_coe, coeff_reflect_of_le P (by omega), PowerSeries.coeff_mk, Finset.mul_sum]
    have hsplit : Finset.range (k + 1) =
        Finset.range (k - j + 1) ∪ Finset.Ico (k - j + 1) (k + 1) := by
      ext l; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.mpr (by intro a ha b hb; simp_all; omega))]
    have htail : ∑ l ∈ Finset.Ico (k - j + 1) (k + 1),
        P.coeff (m - j) * (F ^ l).coeff (k - j) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [coeff_pow_eq_zero_of_coeff_zero hF0 (Finset.mem_Ico.mp hl).1, mul_zero]
    rw [htail, add_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

private lemma reflect_mul_inv_coeff_eq_composition (P Q : R[X]) {m n k : ℕ}
    (hQ : Q.Monic) (hn : Q.natDegree = n) (hkm : k ≤ m) :
    let F : PowerSeries R := 1 - (Q.reflect n : PowerSeries R)
    let H : PowerSeries R := PowerSeries.mk (fun r ↦ ∑ l ∈ Finset.range (r + 1), (F ^ l).coeff r)
    ((P.reflect m : PowerSeries R) * H).coeff k =
      P.coeff (m - k) + ∑ l ∈ Finset.Icc 1 k, (-1 : R) ^ l *
        ∑ c ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 n).filter
          (fun c ↦ ∑ i, c i ≤ k), P.coeff (m - (k - ∑ i, c i)) * ∏ i, Q.coeff (n - c i) := by
  intro F H
  have hF0 : F.coeff 0 = 0 := coeff_one_sub_reflect_zero Q hQ hn
  rw [coeff_reflect_mul_inv_eq_double_sum P hF0 hkm]
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  nth_rw 1 [hrange]
  rw [Finset.sum_insert (by simp)]
  congr 1
  · simp_rw [pow_zero, PowerSeries.coeff_one]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne; rw [Finset.mem_range] at hj; rw [ite_eq_right (fun heq ↦ hne (by omega)),
        mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpow : ∀ s ∈ Finset.range (k + 1),
        (F ^ l).coeff s =
          (-1 : R) ^ l *
            ∑ c ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 n).filter
              (fun c ↦ ∑ i, c i = s), ∏ i, Q.coeff (n - c i) := by
      intro s _
      rw [PowerSeries.coeff_pow, Finset.mul_sum]
      rw [← Finset.sum_filter_of_ne (p := fun f ↦ ∀ i ∈ Finset.range l, 1 ≤ f i ∧ f i ≤ n)]
      · refine Finset.sum_bij (fun f _ i ↦ f i.1) ?_ ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun i ↦ Finset.mem_Icc.mpr (hf.2 i.1 (Finset.mem_range.mpr i.2)), ?_⟩
          rw [Fin.sum_univ_eq_sum_range]
          exact (Finset.mem_finsuppAntidiag.mp hf.1).1
        · intro f₁ hf₁ f₂ hf₂ heq
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hf₁ hf₂
          ext t
          by_cases ht : t < l
          · exact congrFun heq ⟨t, ht⟩
          · have h1 : t ∉ f₁.support := fun h ↦ ht (Finset.mem_range.mp (hf₁.1.2 h))
            have h2 : t ∉ f₂.support := fun h ↦ ht (Finset.mem_range.mp (hf₂.1.2 h))
            rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
        · intro c hc
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hc
          let f : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range l)
            (fun t ↦ if h : t < l then c ⟨t, h⟩ else 0)
            (fun t ht ↦ Finset.mem_range.mpr (by by_contra h; exact ht (dite_eq_right h)))
          have hf_apply : ∀ t : ℕ, f t = if h : t < l then c ⟨t, h⟩ else 0 := fun _ ↦ rfl
          refine ⟨f, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · rw [← Fin.sum_univ_eq_sum_range]
              simpa only [hf_apply, Fin.is_lt, ↓reduceDIte, Fin.eta] using hc.2
            · intro t ht
              rw [Finsupp.mem_support_iff, hf_apply] at ht
              by_contra htl
              exact ht (dite_eq_right (Finset.mem_range.not.mp htl))
            · intro t ht
              rw [hf_apply, dite_eq_left (Finset.mem_range.mp ht)]
              exact Finset.mem_Icc.mp (hc.1 ⟨t, Finset.mem_range.mp ht⟩)
          · funext i
            rw [hf_apply, dite_eq_left i.2]
        · intro f hf
          rw [Finset.mem_filter] at hf
          rw [← Fin.prod_univ_eq_prod_range]
          have hterm : ∀ i : Fin l, F.coeff (f i.1) = (-1 : R) * Q.coeff (n - f i.1) := by
            intro i
            have hi := hf.2 i.1 (Finset.mem_range.mpr i.2)
            rw [coeff_one_sub_reflect_pos Q hn hi.1, ite_eq_left hi.2, neg_one_mul]
          rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_fin]
      · intro f _ hne i hi
        have hFi : F.coeff (f i) ≠ 0 := fun h0 ↦ hne (Finset.prod_eq_zero hi h0)
        have hpos : 1 ≤ f i := by
          by_contra hlt
          have h0 : f i = 0 := by omega
          exact hFi (by rw [h0, hF0])
        refine ⟨hpos, ?_⟩
        by_contra hgt
        rw [coeff_one_sub_reflect_pos Q hn hpos, ite_eq_right hgt] at hFi
        exact hFi rfl
    have hsplit_sum :
        ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * (F ^ l).coeff (k - j) =
          (-1 : R) ^ l * ∑ s ∈ Finset.range (k + 1),
            ∑ c ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 n).filter
                (fun c ↦ ∑ i, c i = s),
              P.coeff (m - (k - ∑ i, c i)) * ∏ i, Q.coeff (n - c i) := by
      rw [sum_range_reflect_mul (fun j ↦ P.coeff (m - j)) (fun s ↦ (F ^ l).coeff s) k,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hpow s hs, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [(Finset.mem_filter.mp hc).2]
    rw [hsplit_sum]
    congr 1
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun ⟨s, hs, hmem, hsum⟩ ↦ ⟨hmem, hsum ▸ Nat.lt_succ_iff.mp hs⟩,
        fun ⟨hmem, hle⟩ ↦ ⟨∑ i, c i, Nat.lt_succ_of_le hle, hmem, rfl⟩⟩
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

private lemma reflect_mul_inv_coeff_eq_multinomial (P Q : R[X]) {m n k : ℕ}
    (hQ : Q.Monic) (hn : Q.natDegree = n) (hkm : k ≤ m) :
    let F : PowerSeries R := 1 - (Q.reflect n : PowerSeries R)
    let H : PowerSeries R := PowerSeries.mk (fun r ↦ ∑ l ∈ Finset.range (r + 1), (F ^ l).coeff r)
    ((P.reflect m : PowerSeries R) * H).coeff k =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
          (fun α ↦ ∑ j : Fin n, (j.1 + 1) * α j ≤ k),
        (-1 : R) ^ (∑ j, α j) * (Nat.multinomial Finset.univ α : R) *
          P.coeff (m - (k - ∑ j : Fin n, (j.1 + 1) * α j)) *
            ∏ j : Fin n, Q.coeff (n - (j.1 + 1)) ^ α j := by
  intro F H
  have hF0 : F.coeff 0 = 0 := coeff_one_sub_reflect_zero Q hQ hn
  rw [coeff_reflect_mul_inv_eq_double_sum P hF0 hkm]
  have hpow_coeff : ∀ l s : ℕ,
      (F ^ l).coeff s =
        ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) l).filter
            (fun α ↦ ∑ j : Fin n, (j.1 + 1) * α j = s),
          (-1 : R) ^ (∑ j, α j) * (Nat.multinomial Finset.univ α : R) *
            ∏ j : Fin n, Q.coeff (n - (j.1 + 1)) ^ α j := by
    intro l s
    rw [show F = ∑ j : Fin n,
        PowerSeries.C (-Q.coeff (n - (j.1 + 1))) * PowerSeries.X ^ (j.1 + 1) from
        one_sub_reflect_eq_sum Q hQ hn,
      Finset.sum_pow_eq_sum_piAntidiag, _root_.map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hsign :
        ∏ j : Fin n, (-Q.coeff (n - (j.1 + 1))) ^ α j =
          (-1 : R) ^ (∑ j : Fin n, α j) * ∏ j : Fin n, Q.coeff (n - (j.1 + 1)) ^ α j := by
      have hterm : ∀ j : Fin n,
          (-Q.coeff (n - (j.1 + 1))) ^ α j =
            (-1 : R) ^ α j * Q.coeff (n - (j.1 + 1)) ^ α j := fun j ↦ by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    have hprod_term :
        (Nat.multinomial Finset.univ α : PowerSeries R) *
          ∏ j : Fin n,
            (PowerSeries.C (-Q.coeff (n - (j.1 + 1))) * PowerSeries.X ^ (j.1 + 1)) ^ α j =
        PowerSeries.C ((Nat.multinomial Finset.univ α : R) *
            ((-1 : R) ^ (∑ j : Fin n, α j) *
              ∏ j : Fin n, Q.coeff (n - (j.1 + 1)) ^ α j)) *
          PowerSeries.X ^ (∑ j : Fin n, (j.1 + 1) * α j) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
      rw [hsign, ← map_natCast PowerSeries.C, ← mul_assoc, ← _root_.map_mul]
    rw [hprod_term, PowerSeries.coeff_C_mul_X_pow]
    by_cases hw : ∑ j : Fin n, (j.1 + 1) * α j = s
    · rw [ite_eq_left hw.symm, ite_eq_left hw]
      ring
    · rw [ite_eq_right (Ne.symm hw), ite_eq_right hw]
  have hclean : ∀ l ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (k + 1), P.coeff (m - j) * (F ^ l).coeff (k - j) =
        ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) l).filter
            (fun α ↦ ∑ i : Fin n, (i.1 + 1) * α i ≤ k),
          (-1 : R) ^ (∑ i, α i) * (Nat.multinomial Finset.univ α : R) *
            P.coeff (m - (k - ∑ i : Fin n, (i.1 + 1) * α i)) *
              ∏ i : Fin n, Q.coeff (n - (i.1 + 1)) ^ α i := by
    intro l _
    rw [sum_range_reflect_mul (fun j ↦ P.coeff (m - j)) (fun s ↦ (F ^ l).coeff s) k]
    have hsum_s :
        ∑ s ∈ Finset.range (k + 1), P.coeff (m - (k - s)) * (F ^ l).coeff s =
          ∑ s ∈ Finset.range (k + 1),
            ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) l).filter
                (fun α ↦ ∑ i : Fin n, (i.1 + 1) * α i = s),
              (-1 : R) ^ (∑ i, α i) * (Nat.multinomial Finset.univ α : R) *
                P.coeff (m - (k - ∑ i : Fin n, (i.1 + 1) * α i)) *
                  ∏ i : Fin n, Q.coeff (n - (i.1 + 1)) ^ α i := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hpow_coeff l s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [(Finset.mem_filter.mp hα).2]
      ring
    rw [hsum_s, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext α
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨s, hs, hmem, hw⟩ ↦ ⟨hmem, hw ▸ Nat.lt_succ_iff.mp hs⟩,
        fun ⟨hmem, hle⟩ ↦ ⟨∑ i : Fin n, (i.1 + 1) * α i, Nat.lt_succ_of_le hle, hmem, rfl⟩⟩
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [Finset.sum_congr rfl hclean, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag,
      Finset.mem_univ, Fintype.mem_piFinset]
    constructor
    · rintro ⟨l, _, ⟨_, _⟩, hw⟩
      refine ⟨fun j ↦ ?_, hw⟩
      have hle : α j ≤ ∑ i : Fin n, (i.1 + 1) * α i :=
        (Nat.le_mul_of_pos_left (α j) (Nat.succ_pos j.1)).trans
          (Finset.single_le_sum (f := fun i : Fin n ↦ (i.1 + 1) * α i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      omega
    · rintro ⟨_, hw⟩
      refine ⟨∑ j : Fin n, α j, ?_, ⟨rfl, fun _ _ ↦ trivial⟩, hw⟩
      have hle : ∑ j : Fin n, α j ≤ ∑ j : Fin n, (j.1 + 1) * α j :=
        Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (α j) (Nat.succ_pos j.1)
      omega
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at h₁ h₂
    exact hne (h₁.1.1.symm.trans h₂.1.1)

/-- **Coefficient-only monic divisibility criterion (composition form)**: over any commutative
ring `R`, a monic polynomial `Q` of degree `n ≤ m` divides `P` (with `P.natDegree ≤ m`) if and
only if the ordered-composition convolution of the reversed coefficients of `P` and `Q` vanishes
for all `k ∈ Finset.Icc (m - n + 1) m`. -/
theorem dvd_iff_forall_composition_eq_zero {P Q : R[X]} {m n : ℕ}
    (hm : P.natDegree ≤ m) (hQ : Q.Monic) (hn : Q.natDegree = n) (hnm : n ≤ m) :
    let a : ℕ → R := fun j ↦ P.coeff (m - j)
    let b : ℕ → R := fun j ↦ Q.coeff (n - j)
    Q ∣ P ↔
      ∀ k ∈ Finset.Icc (m - n + 1) m,
        a k + ∑ l ∈ Finset.Icc 1 k, (-1 : R) ^ l *
          ∑ c ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 n).filter
            (fun c ↦ ∑ i, c i ≤ k), a (k - ∑ i, c i) * ∏ i, b (c i) = 0 := by
  intro a b
  set F : PowerSeries R := 1 - (Q.reflect n : PowerSeries R)
  set H : PowerSeries R := PowerSeries.mk (fun r ↦ ∑ l ∈ Finset.range (r + 1), (F ^ l).coeff r)
  have hQH : (Q.reflect n : PowerSeries R) * H = 1 := by
    rw [show (Q.reflect n : PowerSeries R) = 1 - F from by simp [F]]
    exact one_sub_mul_mk_sum_pow_eq_one (coeff_one_sub_reflect_zero Q hQ hn)
  rw [dvd_iff_forall_reflect_mul_coeff_eq_zero' hm hQ hn hnm H hQH]
  refine forall₂_congr fun k hk ↦ ?_
  rw [reflect_mul_inv_coeff_eq_composition P Q hQ hn (Finset.mem_Icc.mp hk).2]

/-- **Coefficient-only monic divisibility criterion (multinomial form)**: over any commutative ring
`R`, a monic polynomial `Q` of degree `n ≤ m` divides `P` (with `P.natDegree ≤ m`) if and only if
the multinomial convolution of the reversed coefficients of `P` and `Q` vanishes for all
`k ∈ Finset.Icc (m - n + 1) m`. -/
theorem dvd_iff_forall_multinomial_eq_zero {P Q : R[X]} {m n : ℕ}
    (hm : P.natDegree ≤ m) (hQ : Q.Monic) (hn : Q.natDegree = n) (hnm : n ≤ m) :
    let a : ℕ → R := fun j ↦ P.coeff (m - j)
    let b : ℕ → R := fun j ↦ Q.coeff (n - j)
    Q ∣ P ↔
      ∀ k ∈ Finset.Icc (m - n + 1) m,
        ∑ α ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
            (fun α ↦ ∑ j : Fin n, (j.1 + 1) * α j ≤ k),
          (-1 : R) ^ (∑ j, α j) * (Nat.multinomial Finset.univ α : R) *
            a (k - ∑ j : Fin n, (j.1 + 1) * α j) * ∏ j : Fin n, b (j.1 + 1) ^ α j = 0 := by
  intro a b
  have hcomp := dvd_iff_forall_composition_eq_zero hm hQ hn hnm
  dsimp only at hcomp
  rw [hcomp]
  refine forall₂_congr fun k hk ↦ ?_
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  rw [← reflect_mul_inv_coeff_eq_composition P Q hQ hn hkm,
    reflect_mul_inv_coeff_eq_multinomial P Q hQ hn hkm]

end MonicDivisibility

section DivisionByMonicSplit

variable {R : Type*} [CommRing R]

private lemma reflect_sum_hsymm_eq_trunc (X_m : Multiset R) (r : ℕ) :
    let Q_r : R[X] :=
      ∑ s ∈ Finset.range (r + 1), C (PaperLib.Multiset.hsymm X_m s) * X ^ (r - s)
    ((Q_r.reflect r : R[X]) : PowerSeries R) =
      PowerSeries.mk (fun s ↦ if s ≤ r then PaperLib.Multiset.hsymm X_m s else 0) := by
  intro Q_r
  have hdeg : Q_r.natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ fun s _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  ext t
  rw [coeff_coe, PowerSeries.coeff_mk]
  by_cases ht : t ≤ r
  · rw [ite_eq_left ht, coeff_reflect_of_le Q_r ht]
    simp only [Q_r, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single t]
    · rw [ite_eq_left rfl]
    · intro s hs hne
      rw [Finset.mem_range] at hs; rw [ite_eq_right (by omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hmem
  · rw [ite_eq_right ht]
    exact coeff_reflect_eq_zero_of_lt hdeg (Nat.lt_of_not_le ht)

/-- Explicit polynomial division of `X ^ (m + r)` by `P = (X_m.map (X - C ·)).prod`:
`P * Q_r = X ^ (m + r) + R_r`, where `Q_r` has `hsymm` coefficients and `R_r` has degree
strictly less than `m = X_m.card` (when `1 ≤ m`). -/
theorem prod_X_sub_C_mul_hsymm_quot (X_m : Multiset R) (r : ℕ) :
    let m : ℕ := X_m.card
    let P : R[X] := (X_m.map fun x ↦ X - C x).prod
    let Q_r : R[X] :=
      ∑ s ∈ Finset.range (r + 1), C (PaperLib.Multiset.hsymm X_m s) * X ^ (r - s)
    let R_r : R[X] := ∑ k ∈ Finset.Icc 1 m,
      C (-∑ j ∈ Finset.range k,
        P.coeff (m - j) * PaperLib.Multiset.hsymm X_m (k + r - j)) * X ^ (m - k)
    P * Q_r = X ^ (m + r) + R_r := by
  intro m P Q_r R_r
  nontriviality R
  have hPdeg : P.natDegree = m := natDegree_multiset_prod_X_sub_C_eq_card X_m
  have hQdeg : Q_r.natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ fun s _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have hPH : ((P.reflect m : R[X]) : PowerSeries R) *
      PowerSeries.mk (PaperLib.Multiset.hsymm X_m) = 1 := by
    simpa only [map_one] using
      reflect_mul_mk_hsymm_eq_C (P := P) (a₀ := 1) (X_m := X_m) (m := m) (by simp [P]) rfl
  set S_r : PowerSeries R :=
    PowerSeries.mk (fun s ↦ if s ≤ r then 0 else PaperLib.Multiset.hsymm X_m s)
  have hdecomp : PowerSeries.mk (PaperLib.Multiset.hsymm X_m) =
      ((Q_r.reflect r : R[X]) : PowerSeries R) + S_r := by
    rw [reflect_sum_hsymm_eq_trunc X_m r]
    ext s
    simp only [_root_.map_add, PowerSeries.coeff_mk, S_r]
    split_ifs <;> simp
  have hmul_series : ((P.reflect m * Q_r.reflect r : R[X]) : PowerSeries R) =
      1 - (P.reflect m : PowerSeries R) * S_r := by
    rw [coe_mul]
    exact eq_sub_of_add_eq (by rw [← mul_add, ← hdecomp, hPH])
  have hPQ_deg : (P.reflect m * Q_r.reflect r).natDegree ≤ m + r :=
    natDegree_mul_le.trans (Nat.add_le_add
      (by simpa [hPdeg] using (natDegree_reflect_le (p := P) (N := m)))
      (by have := natDegree_reflect_le (p := Q_r) (N := r); omega))
  have href : (P * Q_r).reflect (m + r) = (X ^ (m + r) + R_r).reflect (m + r) := by
    rw [reflect_mul P Q_r hPdeg.le hQdeg, ← coe_inj, hmul_series]
    ext t
    by_cases ht_le : t ≤ m + r
    · rw [_root_.map_sub, PowerSeries.coeff_one, coeff_coe,
        coeff_reflect_of_le (X ^ (m + r) + R_r) ht_le, coeff_add, coeff_X_pow]
      by_cases ht0 : t = 0
      · subst ht0
        rw [ite_eq_left rfl, tsub_zero, ite_eq_left rfl]
        have hS0 : ((P.reflect m : PowerSeries R) * S_r).coeff 0 = 0 := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp [S_r]
        have hR0 : R_r.coeff (m + r) = 0 := by
          simp only [R_r, finsetSum_coeff, coeff_C_mul_X_pow]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk; rw [ite_eq_right (by omega)]
        rw [hS0, hR0, sub_zero, add_zero]
      · rw [ite_eq_right ht0, zero_sub, ite_eq_right (by omega), zero_add]
        by_cases htr : t ≤ r
        · have hS_zero : ((P.reflect m : PowerSeries R) * S_r).coeff t = 0 := by
            rw [PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hp_sum := Finset.mem_antidiagonal.mp hp
            simp [S_r, show p.2 ≤ r by omega]
          have hR_zero : R_r.coeff (m + r - t) = 0 := by
            simp only [R_r, finsetSum_coeff, coeff_C_mul_X_pow]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk; rw [ite_eq_right (by omega)]
          rw [hS_zero, neg_zero, hR_zero]
        · have hk_mem : t - r ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr (by omega)
          have hS_val : ((P.reflect m : PowerSeries R) * S_r).coeff t =
              ∑ j ∈ Finset.range (t - r),
                P.coeff (m - j) * PaperLib.Multiset.hsymm X_m ((t - r) + r - j) := by
            rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
            have hsplit : Finset.range (t + 1) =
                Finset.range (t - r) ∪ Finset.Ico (t - r) (t + 1) := by
              ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hsplit, Finset.sum_union
              (Finset.disjoint_iff_ne.mpr (by intro a ha b hb; simp_all; omega))]
            have htail : ∑ j ∈ Finset.Ico (t - r) (t + 1),
                ((P.reflect m : R[X]) : PowerSeries R).coeff j * S_r.coeff (t - j) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              rw [Finset.mem_Ico] at hj; simp [S_r, show t - j ≤ r by omega]
            rw [htail, add_zero]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [coeff_coe, coeff_reflect_of_le P (by omega), PowerSeries.coeff_mk,
              ite_eq_right (by omega), show t - r + r - j = t - j by omega]
          have hR_val : R_r.coeff (m + r - t) =
              -∑ j ∈ Finset.range (t - r),
                P.coeff (m - j) * PaperLib.Multiset.hsymm X_m ((t - r) + r - j) := by
            simp only [R_r, finsetSum_coeff, coeff_C_mul_X_pow]
            rw [Finset.sum_eq_single (t - r)]
            · rw [ite_eq_left (by omega)]
            · intro k hk hne; rw [Finset.mem_Icc] at hk; rw [ite_eq_right (by omega)]
            · intro hmem; exact absurd hk_mem hmem
          rw [hS_val, hR_val]
    · have ht_gt : m + r < t := Nat.lt_of_not_le ht_le
      have hLHS0 : ((P.reflect m * Q_r.reflect r : R[X]) : PowerSeries R).coeff t = 0 := by
        rw [coeff_coe]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPQ_deg ht_gt)
      have hRdeg : R_r.natDegree ≤ m + r :=
        natDegree_sum_le_of_forall_le _ _ fun k hk ↦
          (natDegree_C_mul_X_pow_le _ _).trans (by have := (Finset.mem_Icc.mp hk).1; omega)
      have hRHS_deg : (X ^ (m + r) + R_r).natDegree ≤ m + r := by
        simpa only [max_self] using natDegree_add_le_of_le (natDegree_X_pow_le (m + r)) hRdeg
      rw [← hmul_series, hLHS0, coeff_coe, coeff_reflect_eq_zero_of_lt hRHS_deg ht_gt]
  simpa only [reflect_reflect] using congrArg (reflect (m + r)) href

/-- Divisibility of `X ^ (m + r) - C s` by `P = (X_m.map (X - C ·)).prod` (`1 ≤ m = X_m.card`)
is equivalent to vanishing of the first `m - 1` remainder sums and equality of the `m`-th sum
with `s`. -/
theorem prod_X_sub_C_dvd_X_pow_sub_C_iff {X_m : Multiset R} (hm : 1 ≤ X_m.card) (r : ℕ) (s : R) :
    let m : ℕ := X_m.card
    let P : R[X] := (X_m.map fun x ↦ X - C x).prod
    P ∣ X ^ (m + r) - C s ↔
      (∀ k ∈ Finset.Ico 1 m,
        ∑ j ∈ Finset.range k, P.coeff (m - j) * PaperLib.Multiset.hsymm X_m (k + r - j) = 0) ∧
      ∑ j ∈ Finset.range m, P.coeff (m - j) * PaperLib.Multiset.hsymm X_m (m + r - j) = s := by
  intro m P
  nontriviality R
  set Q_r : R[X] := ∑ t ∈ Finset.range (r + 1), C (PaperLib.Multiset.hsymm X_m t) * X ^ (r - t)
  set c : ℕ → R :=
    fun k ↦ ∑ j ∈ Finset.range k, P.coeff (m - j) * PaperLib.Multiset.hsymm X_m (k + r - j)
  set R_r : R[X] := ∑ k ∈ Finset.Icc 1 m, C (-c k) * X ^ (m - k)
  have hdiv := prod_X_sub_C_mul_hsymm_quot X_m r
  dsimp only at hdiv
  change P * Q_r = X ^ (m + r) + R_r at hdiv
  have hsub : X ^ (m + r) - C s = P * Q_r - (R_r + C s) := by rw [hdiv]; ring
  have hPmonic : P.Monic := monic_multisetProd_X_sub_C X_m
  have hPdeg : P.natDegree = m := natDegree_multiset_prod_X_sub_C_eq_card X_m
  have hRdeg : (R_r + C s).natDegree < m := by
    by_cases hm1 : m = 1
    · have hR : R_r = C (-c 1) := by simp [R_r, hm1]
      rw [hm1, hR, ← map_add, natDegree_C]
      exact Nat.zero_lt_one
    · have hR1 : R_r.natDegree ≤ m - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun k hk ↦
          (natDegree_C_mul_X_pow_le _ _).trans (by have := (Finset.mem_Icc.mp hk).1; omega)
      have hRC : (R_r + C s).natDegree ≤ m - 1 :=
        (natDegree_add_le_of_le hR1 (natDegree_C s).le).trans_eq (max_eq_left (Nat.zero_le _))
      omega
  have hdvd_iff : P ∣ X ^ (m + r) - C s ↔ R_r + C s = 0 := by
    rw [hsub]
    constructor
    · intro hdvd
      rcases (dvd_sub_right (dvd_mul_right P Q_r)).mp hdvd with ⟨T, hT⟩
      by_cases hT0 : T = 0
      · rw [hT0, mul_zero] at hT; exact hT
      · exfalso
        have hdeg_eq : (R_r + C s).natDegree = P.natDegree + T.natDegree := by
          rw [hT]; exact hPmonic.natDegree_mul' hT0
        omega
    · intro h0; rw [h0, sub_zero]; exact dvd_mul_right P Q_r
  rw [hdvd_iff]
  constructor
  · intro h0
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Finset.mem_Ico] at hk
      have hc := congrArg (fun f : R[X] ↦ f.coeff (m - k)) h0
      rw [coeff_zero, coeff_add, coeff_C, ite_eq_right (by omega), add_zero] at hc
      simp only [R_r, finsetSum_coeff, coeff_C_mul_X_pow] at hc
      rw [Finset.sum_eq_single k] at hc
      · exact neg_eq_zero.mp (by simpa using hc)
      · intro k' hk' hne; rw [Finset.mem_Icc] at hk'; rw [ite_eq_right (by omega)]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩) hmem
    · have hc := congrArg (fun f : R[X] ↦ f.coeff 0) h0
      rw [coeff_zero, coeff_add, coeff_C, ite_eq_left rfl] at hc
      simp only [R_r, finsetSum_coeff, coeff_C_mul_X_pow] at hc
      rw [Finset.sum_eq_single m] at hc
      · rw [ite_eq_left (Nat.sub_self m).symm] at hc; exact eq_of_neg_add_eq_zero hc
      · intro k' hk' hne; rw [Finset.mem_Icc] at hk'; rw [ite_eq_right (by omega)]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hmem
  · rintro ⟨hIco, hm_eq⟩
    ext t
    rw [coeff_zero, coeff_add, coeff_C]
    simp only [R_r, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases ht0 : t = 0
    · subst ht0
      rw [ite_eq_left rfl, Finset.sum_eq_single m]
      · rw [ite_eq_left (Nat.sub_self m).symm, show c m = s from hm_eq, neg_add_cancel]
      · intro k hk hne; rw [Finset.mem_Icc] at hk; rw [ite_eq_right (by omega)]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hmem
    · rw [ite_eq_right ht0, add_zero]
      by_cases htm : t < m
      · rw [Finset.sum_eq_single (m - t)]
        · rw [ite_eq_left (by omega),
            show c (m - t) = 0 from hIco (m - t) (Finset.mem_Ico.mpr (by omega)), neg_zero]
        · intro k hk hne; rw [Finset.mem_Icc] at hk; rw [ite_eq_right (by omega)]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr (by omega)) hmem
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk; rw [ite_eq_right (by omega)]

/-- Over an integral domain `R`, if `X_m` contains at least one nonzero element, then for every
`r : ℕ`, `P = (X_m.map (X - C ·)).prod` does not divide `X ^ (m + r)`, so at least one remainder
sum `∑ j ∈ Finset.range k, (-1) ^ j * X_m.esymm j * PaperLib.Multiset.hsymm X_m (k + r - j)`
(`1 ≤ k ≤ m`) is nonzero. -/
theorem not_forall_sum_coeff_mul_hsymm_eq_zero_of_exists_ne_zero [IsDomain R]
    {X_m : Multiset R} (hx : ∃ x ∈ X_m, x ≠ 0) (r : ℕ) :
    ∃ k ∈ Finset.Icc 1 X_m.card,
      ∑ j ∈ Finset.range k,
        (-1 : R) ^ j * X_m.esymm j * PaperLib.Multiset.hsymm X_m (k + r - j) ≠ 0 := by
  rcases hx with ⟨x, hx_mem, hx_ne⟩
  have hm : 1 ≤ X_m.card := Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hx_mem
  set P : R[X] := (X_m.map fun w ↦ X - C w).prod
  have hPcoeff : ∀ k ∈ Finset.Icc 1 X_m.card,
      ∑ j ∈ Finset.range k, P.coeff (X_m.card - j) * PaperLib.Multiset.hsymm X_m (k + r - j) =
        ∑ j ∈ Finset.range k,
          (-1 : R) ^ j * X_m.esymm j * PaperLib.Multiset.hsymm X_m (k + r - j) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Multiset.prod_X_sub_C_coeff X_m (by omega), show X_m.card - (X_m.card - j) = j by omega]
  by_contra hforall
  push Not at hforall
  have hdvd : P ∣ X ^ (X_m.card + r) := by
    have hiff := prod_X_sub_C_dvd_X_pow_sub_C_iff hm r (0 : R)
    dsimp only at hiff
    rw [map_zero, sub_zero] at hiff
    refine hiff.mpr ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Finset.mem_Ico] at hk
      rw [hPcoeff k (Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩)]
      exact hforall k (Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩)
    · rw [hPcoeff X_m.card (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)]
      exact hforall X_m.card (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
  have hx_dvd : X - C x ∣ P := Multiset.dvd_prod (Multiset.mem_map.mpr ⟨x, hx_mem, rfl⟩)
  obtain ⟨T, hT⟩ := hx_dvd.trans hdvd
  have heval := congrArg (eval x) hT
  simp only [eval_pow, eval_X, eval_mul, eval_sub, eval_C, sub_self, zero_mul] at heval
  exact hx_ne (eq_zero_of_pow_eq_zero heval)

end DivisionByMonicSplit

section PrescribedCoeff

variable {R : Type*} [CommRing R]

/-- Prescribed-coefficient divisibility criterion for a polynomial `B` of degree `N ≥ X_m.card`. -/
theorem prod_X_sub_C_dvd_monic_iff (X_m : Multiset R) {B : R[X]} {N : ℕ}
    (hBN : B.natDegree = N) (hmN : X_m.card ≤ N) :
    (X_m.map fun x ↦ X - C x).prod ∣ B ↔
      ∀ k ∈ Finset.Icc (N - X_m.card + 1) N,
        ∑ j ∈ Finset.range (k + 1),
          B.coeff (N - (k - j)) * PaperLib.Multiset.hsymm X_m j = 0 := by
  rw [prod_X_sub_C_dvd_iff_forall_sum_coeff_mul_hsymm_eq_zero hBN.le hmN]
  refine forall₂_congr fun k _ ↦ ?_
  rw [sum_range_reflect_mul (fun j ↦ B.coeff (N - j)) (PaperLib.Multiset.hsymm X_m) k]

/-- Existential prescribed-coefficient monic multiple criterion: over a nontrivial commutative ring
`R`, `P = (X_m.map (X - C ·)).prod` has a monic multiple of degree `N ≥ X_m.card` with all
non-leading coefficients in `D : Set R` if and only if there exists a sequence `b : ℕ → R` with
`b 0 = 1`, `b j ∈ D` for `1 ≤ j ≤ N`, and
`∑ j ∈ range (k + 1), b (k - j) * PaperLib.Multiset.hsymm X_m j = 0` for
`N - X_m.card < k ≤ N`. -/
theorem exists_monic_mul_prod_X_sub_C_coeff_mem_iff [Nontrivial R]
    (X_m : Multiset R) {N : ℕ} (hmN : X_m.card ≤ N) (D : Set R) :
    (∃ B : R[X], B.Monic ∧ B.natDegree = N ∧
        (∀ j ∈ Finset.Icc 1 N, B.coeff (N - j) ∈ D) ∧
        (X_m.map fun x ↦ X - C x).prod ∣ B) ↔
      ∃ b : ℕ → R, b 0 = 1 ∧ (∀ j ∈ Finset.Icc 1 N, b j ∈ D) ∧
        ∀ k ∈ Finset.Icc (N - X_m.card + 1) N,
          ∑ j ∈ Finset.range (k + 1), b (k - j) * PaperLib.Multiset.hsymm X_m j = 0 := by
  constructor
  · rintro ⟨B, hB, hBN, hBD, hdvd⟩
    refine ⟨fun j ↦ B.coeff (N - j), ?_, hBD, (prod_X_sub_C_dvd_monic_iff X_m hBN hmN).mp hdvd⟩
    dsimp only
    rw [tsub_zero, ← hBN, hB.coeff_natDegree]
  · rintro ⟨b, hb0, hbD, hsum⟩
    set B : R[X] := X ^ N + ∑ j ∈ Finset.Icc 1 N, C (b j) * X ^ (N - j)
    have hB_coeff_gt : ∀ t : ℕ, N < t → B.coeff t = 0 := by
      intro t ht
      simp only [B, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [ite_eq_right (by omega), zero_add]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [ite_eq_right (by omega)]
    have hB_coeff_N : B.coeff N = 1 := by
      simp only [B, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
      have hzero : ∑ x ∈ Finset.Icc 1 N, (if N = N - x then b x else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [ite_eq_right (by omega)]
      simp [hzero]
    have hBN : B.natDegree = N :=
      natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hB_coeff_gt)
        (by rw [hB_coeff_N]; exact one_ne_zero)
    have hB_monic : B.Monic := by
      rw [Monic.def, leadingCoeff, hBN, hB_coeff_N]
    have hB_coeff : ∀ j ≤ N, B.coeff (N - j) = b j := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [tsub_zero, hB_coeff_N, hb0]
      · simp only [B, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
        rw [ite_eq_right (by omega), zero_add, Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]
        · intro j' hj' hne
          rw [Finset.mem_Icc] at hj'
          rw [ite_eq_right (by omega)]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hj⟩) hmem
    refine ⟨B, hB_monic, hBN, fun j hj ↦ ?_, ?_⟩
    · rw [hB_coeff j (Finset.mem_Icc.mp hj).2]; exact hbD j hj
    · rw [prod_X_sub_C_dvd_monic_iff X_m hBN hmN]
      intro k hk
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have hcongr : ∑ j ∈ Finset.range (k + 1),
            B.coeff (N - (k - j)) * PaperLib.Multiset.hsymm X_m j =
          ∑ j ∈ Finset.range (k + 1), b (k - j) * PaperLib.Multiset.hsymm X_m j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hB_coeff (k - j) (by omega)]
      rw [hcongr]; exact hsum k hk

/-- Finite-tuple variant of `PaperLib.Polynomial.exists_monic_mul_prod_X_sub_C_coeff_mem_iff`
indexed by `Fin N → R`. -/
theorem exists_monic_mul_prod_X_sub_C_coeff_mem_iff_fin [Nontrivial R]
    (X_m : Multiset R) {N : ℕ} (hmN : X_m.card ≤ N) (D : Set R) :
    (∃ B : R[X], B.Monic ∧ B.natDegree = N ∧
        (∀ j ∈ Finset.Icc 1 N, B.coeff (N - j) ∈ D) ∧
        (X_m.map fun x ↦ X - C x).prod ∣ B) ↔
      ∃ b : Fin N → R, (∀ j : Fin N, b j ∈ D) ∧
        ∀ k ∈ Finset.Icc (N - X_m.card + 1) N,
          ∑ j ∈ Finset.range (k + 1),
            (if h0 : k - j = 0 then (1 : R)
              else if hN : k - j ≤ N then b ⟨k - j - 1, by omega⟩ else 0) *
              PaperLib.Multiset.hsymm X_m j = 0 := by
  rw [exists_monic_mul_prod_X_sub_C_coeff_mem_iff X_m hmN D]
  constructor
  · rintro ⟨b, hb0, hbD, hsum⟩
    refine ⟨fun j ↦ b (j.1 + 1), fun j ↦ hbD (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, j.2⟩), ?_⟩
    intro k hk
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have heq :
        ∑ j ∈ Finset.range (k + 1),
          (if h0 : k - j = 0 then (1 : R)
            else if hN : k - j ≤ N then b ((⟨k - j - 1, by omega⟩ : Fin N).1 + 1) else 0) *
            PaperLib.Multiset.hsymm X_m j =
        ∑ j ∈ Finset.range (k + 1), b (k - j) * PaperLib.Multiset.hsymm X_m j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h0 hN
      · rw [h0, hb0]
      · simp only [Nat.sub_add_cancel (by omega : 1 ≤ k - j)]
      · omega
    rw [heq]; exact hsum k hk
  · rintro ⟨b, hbD, hsum⟩
    let b' : ℕ → R := fun r ↦
      if h0 : r = 0 then 1 else if hN : r ≤ N then b ⟨r - 1, by omega⟩ else 0
    refine ⟨b', by simp [b'], fun j hj ↦ ?_, fun k hk ↦ hsum k hk⟩
    rw [Finset.mem_Icc] at hj
    simp only [b', show j ≠ 0 by omega, ↓reduceDIte, hj.2]
    exact hbD ⟨j - 1, by omega⟩

/-- Prescribed-coefficient monic multiple criterion for a monic split polynomial `P` over an
integral domain `R`. -/
theorem exists_monic_mul_coeff_mem_iff_of_splits [IsDomain R] {P : R[X]}
    (hP : P.Monic) (hsplit : P.Splits) {N : ℕ} (hmN : P.natDegree ≤ N) (D : Set R) :
    (∃ B : R[X], B.Monic ∧ B.natDegree = N ∧
        (∀ j ∈ Finset.Icc 1 N, B.coeff (N - j) ∈ D) ∧ P ∣ B) ↔
      ∃ b : ℕ → R, b 0 = 1 ∧ (∀ j ∈ Finset.Icc 1 N, b j ∈ D) ∧
        ∀ k ∈ Finset.Icc (N - P.natDegree + 1) N,
          ∑ j ∈ Finset.range (k + 1), b (k - j) * PaperLib.Multiset.hsymm P.roots j = 0 := by
  have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp hsplit
  conv_lhs => rw [hsplit.eq_prod_roots_of_monic hP]
  simpa only [hcard] using exists_monic_mul_prod_X_sub_C_coeff_mem_iff P.roots (by omega) D

end PrescribedCoeff

section Witnesses

private lemma filter_piFinset_one_singleton :
    ((Fintype.piFinset fun _ : Fin 1 ↦ ({1} : Finset ℕ)).filter
      (fun c ↦ ∑ i, c i ≤ 1)) = {fun _ ↦ 1} := by
  ext c
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton, Fin.sum_univ_one]
  constructor
  · intro hc
    funext i
    rcases i with ⟨i, hi⟩
    have hi0 : i = 0 := by omega
    subst hi0; exact hc.1 ⟨0, hi⟩
  · rintro rfl
    exact ⟨fun _ ↦ rfl, le_rfl⟩

/-- Positive Vieta submultiset witness over `ℤ`: `{1, 2} ≤ P.roots` for
`P = (X - 1) * (X - 2) * (X - 3)`, with `Q = (X - 1) * (X - 2) ∣ P` and `c₂ = c₃ = 0`. -/
theorem submultiset_roots_witness_pos_int :
    let J : Multiset ℤ := {1, 2}
    let P : ℤ[X] := (X - 1) * (X - 2) * (X - 3)
    let Q : ℤ[X] := (J.map fun w ↦ X - C w).prod
    Q ∣ P ∧
      ∀ k ∈ Finset.Icc (P.natDegree - J.card + 1) P.natDegree,
        ∑ j ∈ Finset.range (k + 1),
          P.coeff (P.natDegree - j) * PaperLib.Multiset.hsymm J (k - j) = 0 := by
  intro J P Q
  have hQ : Q = (X - 1) * (X - 2) := by
    change (Multiset.map (fun w ↦ X - C w) ((1 : ℤ) ::ₘ ({2} : Multiset ℤ))).prod =
      (X - 1) * (X - 2)
    simp
  have hdvd : Q ∣ P := by rw [hQ]; exact dvd_mul_right _ _
  have hdeg_eq : P.natDegree = 3 := by
    have hPeq : P = (({1, 2, 3} : Multiset ℤ).map fun w ↦ X - C w).prod := by
      change P = (Multiset.map (fun w ↦ X - C w)
        ((1 : ℤ) ::ₘ ((2 : ℤ) ::ₘ ({3} : Multiset ℤ)))).prod
      simp [P, mul_assoc]
    rw [hPeq, natDegree_multiset_prod_X_sub_C_eq_card]; decide
  refine ⟨hdvd, ?_⟩
  rw [hdeg_eq]
  exact (prod_X_sub_C_dvd_iff_forall_sum_coeff_mul_hsymm_eq_zero hdeg_eq.le (by decide)).mp hdvd

/-- Negative Vieta submultiset witness over `ℤ`: for `P = (X - 1) * (X - 2)` and `J = {1, 3}`,
`Q = (X - 1) * (X - 3)` does not divide `P`, and the `k = 2` Vieta sum is nonzero. -/
theorem submultiset_roots_witness_neg_int :
    let J : Multiset ℤ := {1, 3}
    let P : ℤ[X] := (X - 1) * (X - 2)
    let Q : ℤ[X] := (J.map fun w ↦ X - C w).prod
    ¬ (Q ∣ P) ∧
      ∃ k ∈ Finset.Icc (P.natDegree - J.card + 1) P.natDegree,
        ∑ j ∈ Finset.range (k + 1),
          P.coeff (P.natDegree - j) * PaperLib.Multiset.hsymm J (k - j) ≠ 0 := by
  intro J P Q
  have hQ : Q = (X - 1) * (X - 3) := by
    change (Multiset.map (fun w ↦ X - C w) ((1 : ℤ) ::ₘ ({3} : Multiset ℤ))).prod =
      (X - 1) * (X - 3)
    simp
  have hndvd : ¬ (Q ∣ P) := by
    rintro ⟨T, hT⟩
    have heval := congrArg (eval (3 : ℤ)) hT
    rw [hQ] at heval; norm_num [P] at heval
  have hdeg_eq : P.natDegree = 2 := by
    have hPeq : P = (({1, 2} : Multiset ℤ).map fun w ↦ X - C w).prod := by
      change P = (Multiset.map (fun w ↦ X - C w) ((1 : ℤ) ::ₘ ({2} : Multiset ℤ))).prod
      simp [P]
    rw [hPeq, natDegree_multiset_prod_X_sub_C_eq_card]; decide
  refine ⟨hndvd, ?_⟩
  rw [hdeg_eq]
  by_contra hzero; push Not at hzero
  exact hndvd ((prod_X_sub_C_dvd_iff_forall_sum_coeff_mul_hsymm_eq_zero hdeg_eq.le
    (by decide)).mpr hzero)

/-- Sharpness witness over `ℚ` showing the composition divisibility criterion fails without
monicity: `Q = 2 * X - 2` divides `P = X - 1` in `ℚ[X]`, yet the `k = 1` composition sum equals
`1 ≠ 0`. -/
theorem not_dvd_iff_composition_rat :
    let P : ℚ[X] := X - 1
    let Q : ℚ[X] := 2 * X - 2
    let m : ℕ := P.natDegree
    let n : ℕ := Q.natDegree
    Q ∣ P ∧ 1 ≤ n ∧ n ≤ m ∧
      ∃ k ∈ Finset.Icc (m - n + 1) m,
        P.coeff (m - k) + ∑ l ∈ Finset.Icc 1 k, (-1 : ℚ) ^ l *
          ∑ c ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 n).filter
            (fun c ↦ ∑ i, c i ≤ k),
              P.coeff (m - (k - ∑ i, c i)) * ∏ i, Q.coeff (n - c i) ≠ 0 := by
  intro P Q m n
  have hdvd : Q ∣ P := ⟨C (1 / 2 : ℚ), by
    ext k
    simp only [P, Q, coeff_sub, coeff_X, coeff_one, coeff_mul, coeff_C]
    rcases k with _ | _ | k <;> simp [Finset.Nat.sum_antidiagonal_succ]⟩
  have hm : m = 1 := natDegree_X_sub_C (1 : ℚ)
  have hn : n = 1 := by
    have hQ : Q = C (2 : ℚ) * (X - C 1) := by simp only [Q, map_ofNat, mul_sub]; norm_num
    change Q.natDegree = 1
    rw [hQ, natDegree_C_mul (by norm_num), natDegree_X_sub_C]
  refine ⟨hdvd, by omega, by omega, 1, Finset.mem_Icc.mpr (by omega), ?_⟩
  rw [hm, hn]
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, neg_one_mul]
  rw [filter_piFinset_one_singleton, Finset.sum_singleton, Fin.sum_univ_one, Fin.prod_univ_one,
    tsub_self, tsub_zero]
  have hP0 : P.coeff 0 = -1 := by simp [P]
  have hP1 : P.coeff 1 = 1 := by simp [P, coeff_one]
  have hQ0 : Q.coeff 0 = -2 := by
    simp only [Q, coeff_sub, show (2 : ℚ[X]) = C 2 from rfl, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  rw [hP0, hP1, hQ0]
  norm_num

/-- Sharpness witness over `ℤ` showing the composition divisibility criterion fails without
monicity: the `k = 1` composition sum for `P = X + 2` and `Q = 2 * X + 2` vanishes, yet
`¬ (Q ∣ P)` in `ℤ[X]`. -/
theorem not_dvd_iff_composition_int :
    let P : ℤ[X] := X + 2
    let Q : ℤ[X] := 2 * X + 2
    let m : ℕ := P.natDegree
    let n : ℕ := Q.natDegree
    ¬ (Q ∣ P) ∧ 1 ≤ n ∧ n ≤ m ∧
      ∀ k ∈ Finset.Icc (m - n + 1) m,
        P.coeff (m - k) + ∑ l ∈ Finset.Icc 1 k, (-1 : ℤ) ^ l *
          ∑ c ∈ (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc 1 n).filter
            (fun c ↦ ∑ i, c i ≤ k),
              P.coeff (m - (k - ∑ i, c i)) * ∏ i, Q.coeff (n - c i) = 0 := by
  intro P Q m n
  have hm : m = 1 := natDegree_X_add_C (2 : ℤ)
  have hn : n = 1 := by
    have hQ : Q = C (2 : ℤ) * (X + C 1) := by simp only [Q, map_ofNat, mul_add]; norm_num
    change Q.natDegree = 1
    rw [hQ, natDegree_C_mul (by norm_num), natDegree_X_add_C]
  have hndvd : ¬ (Q ∣ P) := by
    rintro ⟨T, hT⟩
    have hlc := congrArg leadingCoeff hT
    have hP_lc : P.leadingCoeff = 1 := (monic_X_add_C (2 : ℤ)).leadingCoeff
    have hQ_lc : Q.leadingCoeff = 2 := by
      rw [leadingCoeff, show Q.natDegree = 1 from hn]
      simp [Q]
    rw [hP_lc, leadingCoeff_mul, hQ_lc] at hlc
    omega
  refine ⟨hndvd, by omega, by omega, fun k hk ↦ ?_⟩
  rw [hm, hn] at hk ⊢
  have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
  subst hk1
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, neg_one_mul]
  rw [filter_piFinset_one_singleton, Finset.sum_singleton, Fin.sum_univ_one, Fin.prod_univ_one,
    tsub_self, tsub_zero]
  have hP0 : P.coeff 0 = 2 := by
    simp only [P, coeff_add, coeff_X, show (2 : ℤ[X]) = C 2 from rfl, coeff_C]
    norm_num
  have hP1 : P.coeff 1 = 1 := by
    simp only [P, coeff_add, coeff_X, show (2 : ℤ[X]) = C 2 from rfl, coeff_C]
    norm_num
  have hQ0 : Q.coeff 0 = 2 := by
    simp only [Q, coeff_add, show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  rw [hP0, hP1, hQ0]
  norm_num

/-- Positive and negative `X ^ (m + r) - C s` divisibility witnesses over `ℤ`: `(X - 1) * (X + 1)`
divides `X ^ 4 - 1`, whereas `X - 1` does not divide `X`. -/
theorem dvd_X_pow_sub_C_witness_int :
    let X_m : Multiset ℤ := {1, -1}
    (X_m.map fun x ↦ X - C x).prod ∣ X ^ (X_m.card + 2) - C (1 : ℤ) ∧
      ¬ (({1} : Multiset ℤ).map fun x ↦ X - C x).prod ∣ X ^ (({1} : Multiset ℤ).card + 0) := by
  intro X_m
  constructor
  · have hP : (X_m.map fun x ↦ X - C x).prod = X ^ 2 - 1 := by
      change (Multiset.map (fun x ↦ X - C x) ((1 : ℤ) ::ₘ ({-1} : Multiset ℤ))).prod = X ^ 2 - 1
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, map_one, map_neg, sub_neg_eq_add]
      ring
    have hcard : X_m.card = 2 := by decide
    rw [hP, hcard]
    exact ⟨X ^ 2 + 1, by simp only [map_one]; ring⟩
  · intro hdvd
    have hiff := (prod_X_sub_C_dvd_X_pow_sub_C_iff (X_m := ({1} : Multiset ℤ)) (by decide) 0 0).mp
    simp only [map_zero, sub_zero] at hiff
    have h1 := (hiff hdvd).2
    have hcard : ({1} : Multiset ℤ).card = 1 := by decide
    rw [hcard, Finset.range_one, Finset.sum_singleton, tsub_zero,
      PaperLib.Multiset.hsymm_one_degree, Multiset.sum_singleton, Multiset.map_singleton,
      Multiset.prod_singleton] at h1
    simp only [coeff_sub, coeff_X_one, coeff_C] at h1
    norm_num at h1

/-- Positive and negative prescribed-coefficient witnesses over `ℤ`: `X - 1` has the monic
degree-`2` multiple `X ^ 2 - 1` with coefficients in `{-1, 0, 1}`, whereas `X - 2` has no monic
degree-`2` multiple with coefficients in `{0, 1}`. -/
theorem prescribed_coeff_witness_int :
    (∃ B : ℤ[X], B.Monic ∧ B.natDegree = 2 ∧
        (∀ j ∈ Finset.Icc 1 2, B.coeff (2 - j) ∈ ({-1, 0, 1} : Set ℤ)) ∧
        (({1} : Multiset ℤ).map fun x ↦ X - C x).prod ∣ B) ∧
      ¬ (∃ B : ℤ[X], B.Monic ∧ B.natDegree = 2 ∧
        (∀ j ∈ Finset.Icc 1 2, B.coeff (2 - j) ∈ ({0, 1} : Set ℤ)) ∧
        (({2} : Multiset ℤ).map fun x ↦ X - C x).prod ∣ B) := by
  constructor
  · refine ⟨X ^ 2 - C (1 : ℤ), monic_X_pow_sub_C (1 : ℤ) (by decide),
      natDegree_X_pow_sub_C (1 : ℤ), ?_, ?_⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj12 : j = 1 ∨ j = 2 := by omega
      rcases hj12 with rfl | rfl <;> simp only [coeff_sub, coeff_X_pow, coeff_C] <;> decide
    · simp only [Multiset.map_singleton, Multiset.prod_singleton, map_one]
      exact ⟨X + 1, by ring⟩
  · rintro ⟨B, hB, hB2, hBD, hdvd⟩
    have heq := (prod_X_sub_C_dvd_monic_iff ({2} : Multiset ℤ) hB2 (by decide)).mp hdvd
    have hsum := heq 2 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      tsub_zero, PaperLib.Multiset.hsymm_singleton] at hsum
    rw [show 2 - (2 - 1) = 1 from rfl, show 2 - 2 = 0 from rfl] at hsum
    norm_num at hsum
    have hB0 : B.coeff 0 = 0 ∨ B.coeff 0 = 1 := by simpa using hBD 2 (by decide)
    have hB1 : B.coeff 1 = 0 ∨ B.coeff 1 = 1 := by simpa using hBD 1 (by decide)
    have hB2' : B.coeff 2 = 1 := by rw [← hB2, ← leadingCoeff, hB.leadingCoeff]
    rw [hB2'] at hsum
    rcases hB0 with h0 | h0 <;> rcases hB1 with h1 | h1 <;> omega

end Witnesses

end Polynomial

end PaperLib
