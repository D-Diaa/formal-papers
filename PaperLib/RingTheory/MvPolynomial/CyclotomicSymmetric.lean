module

public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Root-of-Unity Specializations of Complete Homogeneous Symmetric Polynomials

This module evaluates univariate cyclotomic products, power-sum symmetric polynomials
`MvPolynomial.psum`, and complete homogeneous symmetric polynomials `MvPolynomial.hsymm` and
`PaperLib.Multiset.hsymm` at full and partial orbits of a primitive `d`-th root of unity `ζ` over
an integral domain `R`:

1. **Reciprocal cyclotomic factorizations and periodic geometric inverse**: over any commutative
   ring `R` and `0 < d`, `1 - PowerSeries.X ^ d` and the periodic indicator series
   `PowerSeries.mk (fun n ↦ if d ∣ n then 1 else 0)` are mutual multiplicative inverses in
   `PowerSeries R`. Over an integral domain `R` with `hζ : IsPrimitiveRoot ζ d` and `0 < d`, both
   `∏ i : Fin d, (1 - C (ζ ^ i.val) * X)` and `∏ i : Fin d, (1 - C (ζ ^ (i.val + 1)) * X)` equal
   `1 - X ^ d` in `R[X]` and in `PowerSeries R`.
2. **Power-sum evaluations**: at `(1, ζ, …, ζ ^ (d - 1))` and `(ζ, ζ ^ 2, …, ζ ^ d)`, the degree-`n`
   power sum `MvPolynomial.psum (Fin d) ℤ n` evaluates to `(d : R)` when `d ∣ n` (over any
   commutative ring `R`) and to `0` when `¬ d ∣ n` (over an integral domain `R`).
3. **Full-orbit specializations of `hsymm`**: over an integral domain `R`, evaluating
   `MvPolynomial.hsymm (Fin d) ℤ n` (or `PaperLib.Multiset.hsymm` on `{1, ζ, …, ζ ^ (d - 1)}`,
   `{ζ, …, ζ ^ d}`, or `Polynomial.nthRoots d 1`) gives `1` if `d ∣ n` and `0` otherwise.
4. **Consecutive-power / partial-orbit specializations**: over an integral domain `R`, for `m < d`,
   `h_n(1, ζ, …, ζ ^ m)` equals the `(n % d)`-th coefficient of
   `∏ j ∈ Finset.Ico (m + 1) d, (1 - C (ζ ^ j) * X)` (hence `1` whenever `d ∣ n`); by homogeneity,
   for `1 ≤ l ≤ d`, `h_n(ζ ^ l, …, ζ ^ d)` equals `1` whenever `d ∣ n`.
5. **Sharpness of `[IsDomain R]`**: in `ZMod 8`, `3` is a primitive `2`-nd root of unity, yet
   `h_2(3, 3 ^ 2) = 5 ≠ 1`.

## Main declarations

* `PaperLib.PowerSeries.one_sub_X_pow_mul_mk_dvd_eq_one`,
  `PaperLib.PowerSeries.mk_dvd_mul_one_sub_X_pow_eq_one`: two-sided inverse of `1 - X ^ d` in
  `PowerSeries R` for `0 < d`.
* `PaperLib.Polynomial.prod_X_sub_C_zeta_pow`, `PaperLib.Polynomial.prod_one_sub_C_zeta_pow_mul_X`,
  `PaperLib.Polynomial.prod_one_sub_C_zeta_pow_succ_mul_X`,
  `PaperLib.PowerSeries.prod_one_sub_C_zeta_pow_mul_X`,
  `PaperLib.PowerSeries.prod_one_sub_C_zeta_pow_succ_mul_X`: cyclotomic and reciprocal cyclotomic
  product identities in `R[X]` and `PowerSeries R`.
* `PaperLib.MvPolynomial.aeval_psum_zeta_pow`, `PaperLib.MvPolynomial.aeval_psum_zeta_pow_of_dvd`,
  `PaperLib.MvPolynomial.aeval_psum_zeta_pow_of_not_dvd`,
  `PaperLib.MvPolynomial.aeval_psum_zeta_pow_succ`,
  `PaperLib.MvPolynomial.aeval_psum_zeta_pow_succ_of_dvd`,
  `PaperLib.MvPolynomial.aeval_psum_zeta_pow_succ_of_not_dvd`: root-of-unity evaluations of
  `MvPolynomial.psum`.
* `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow`,
  `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_of_dvd`,
  `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_of_not_dvd`,
  `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_succ`,
  `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_succ_of_dvd`,
  `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_succ_of_not_dvd`,
  `PaperLib.Multiset.hsymm_map_univ_zeta_pow`, `PaperLib.Multiset.hsymm_map_univ_zeta_pow_succ`,
  `PaperLib.Multiset.hsymm_map_range_zeta_pow`, `PaperLib.Polynomial.hsymm_nthRoots_one`:
  full-orbit root-of-unity specializations of `hsymm`.
* `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_prefix`,
  `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_prefix_of_dvd`,
  `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_suffix`,
  `PaperLib.MvPolynomial.aeval_hsymm_zeta_pow_suffix_of_dvd`: consecutive-power prefix and suffix
  specializations of `MvPolynomial.hsymm`.
* `PaperLib.MvPolynomial.isPrimitiveRoot_three_zmod_eight`,
  `PaperLib.MvPolynomial.aeval_hsymm_three_zmod_eight_eq_five`,
  `PaperLib.MvPolynomial.aeval_hsymm_three_zmod_eight_ne_one`: witness in `ZMod 8` showing
  `[IsDomain R]` cannot be dropped.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, §2.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, Chapter 7.
* S. Lang, *Algebra*, 3rd ed., Springer, 2002, Chapter VI, §3.
-/

public section

namespace PaperLib

/-! ### Cyclic reindexing of `d`-th root-of-unity multisets and products -/

private lemma multiset_map_val_univ_fin (d : ℕ) :
    (Finset.univ : Finset (Fin d)).val.map Fin.val = Multiset.range d := by
  have hfin :
      (Finset.univ : Finset (Fin d)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range d := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact congrArg Finset.val hfin

private lemma multiset_map_univ_fin_apply {α : Type*} (d : ℕ) (g : ℕ → α) :
    ((Finset.univ : Finset (Fin d)).val.map fun i : Fin d ↦ g i.val) =
      (Multiset.range d).map g := by
  have h := congrArg (Multiset.map g) (multiset_map_val_univ_fin d)
  simpa only [Multiset.map_map, Function.comp_apply] using h

private lemma multiset_range_succ_map_pow {M : Type*} [Monoid M] (ζ : M) :
    ∀ k : ℕ, (Multiset.range (k + 1)).map (fun i ↦ ζ ^ i) =
      1 ::ₘ (Multiset.range k).map (fun i ↦ ζ ^ (i + 1))
  | 0 => by simp
  | k + 1 => by
    rw [Multiset.range_succ (n := k + 1), Multiset.map_cons, multiset_range_succ_map_pow ζ k,
      Multiset.range_succ (n := k), Multiset.map_cons, Multiset.cons_swap]

private lemma multiset_map_univ_pow_succ_eq {M : Type*} [Monoid M] {d : ℕ} {ζ : M}
    (hζ : ζ ^ d = 1) :
    ((Finset.univ : Finset (Fin d)).val.map fun i : Fin d ↦ ζ ^ (i.val + 1)) =
      (Finset.univ : Finset (Fin d)).val.map fun i : Fin d ↦ ζ ^ i.val := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [multiset_map_univ_fin_apply (k + 1) (fun i ↦ ζ ^ (i + 1)),
      multiset_map_univ_fin_apply (k + 1) (fun i ↦ ζ ^ i),
      multiset_range_succ_map_pow ζ k, Multiset.range_succ, Multiset.map_cons, hζ]

private lemma fin_prod_pow_succ_eq {M α : Type*} [Monoid α] [CommMonoid M] {d : ℕ} {ζ : α}
    (hζ : ζ ^ d = 1) (g : α → M) :
    (∏ i : Fin d, g (ζ ^ (i.val + 1))) = ∏ i : Fin d, g (ζ ^ i.val) := by
  have h := congrArg (fun s : Multiset α ↦ (s.map g).prod) (multiset_map_univ_pow_succ_eq hζ)
  simpa only [Multiset.map_map, Function.comp_apply, Finset.prod_eq_multiset_prod] using h

private lemma fin_sum_pow_succ_eq {M α : Type*} [Monoid α] [AddCommMonoid M] {d : ℕ} {ζ : α}
    (hζ : ζ ^ d = 1) (g : α → M) :
    (∑ i : Fin d, g (ζ ^ (i.val + 1))) = ∑ i : Fin d, g (ζ ^ i.val) := by
  have h := congrArg (fun s : Multiset α ↦ (s.map g).sum) (multiset_map_univ_pow_succ_eq hζ)
  simpa only [Multiset.map_map, Function.comp_apply, Finset.sum_eq_multiset_sum] using h

/-! ### Reciprocal cyclotomic factorizations in `R[X]` and `PowerSeries R` -/

namespace Polynomial

open scoped _root_.Polynomial

section CommRing

variable {R : Type*} [CommRing R]

private lemma reflect_prod_natDegree_le_one {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).reflect s.card = ∏ i ∈ s, (f i).reflect 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hdeg_t : (∏ i ∈ t, f i).natDegree ≤ t.card := by
      calc (∏ i ∈ t, f i).natDegree
          ≤ ∑ i ∈ t, (f i).natDegree := Polynomial.natDegree_prod_le t f
        _ ≤ ∑ _i ∈ t, 1 := Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        _ = t.card := by simp
    rw [Finset.card_insert_of_notMem hat, add_comm t.card 1, Finset.prod_insert hat,
      Finset.prod_insert hat,
      Polynomial.reflect_mul (f a) (∏ i ∈ t, f i) (hf a (Finset.mem_insert_self a t)) hdeg_t,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma reflect_one_X_sub_C (a : R) :
    (Polynomial.X - Polynomial.C a).reflect 1 = 1 - Polynomial.C a * Polynomial.X := by
  rw [sub_eq_add_neg, ← map_neg Polynomial.C, Polynomial.reflect_add, Polynomial.reflect_one_X,
    Polynomial.reflect_C, pow_one, map_neg, neg_mul, ← sub_eq_add_neg]

end CommRing

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, the monic polynomial `X ^ d - 1` (`0 < d`) factors over the powers
of a primitive `d`-th root of unity `ζ` as `∏ i : Fin d, (X - C (ζ ^ i.val))`. -/
theorem prod_X_sub_C_zeta_pow {d : ℕ} (hd : 0 < d) {ζ : R} (hζ : IsPrimitiveRoot ζ d) :
    ∏ i : Fin d, (Polynomial.X - Polynomial.C (ζ ^ i.val)) = Polynomial.X ^ d - 1 := by
  have hmonic : (Polynomial.X ^ d - Polynomial.C (1 : R)).Monic :=
    Polynomial.monic_X_pow_sub_C (1 : R) hd.ne'
  have hcard :
      (Polynomial.X ^ d - Polynomial.C (1 : R)).roots.card =
        (Polynomial.X ^ d - Polynomial.C (1 : R)).natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C, ← Polynomial.nthRoots, hζ.card_nthRoots_one]
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  rw [← Polynomial.nthRoots, hζ.nthRoots_eq (one_pow d), Multiset.map_map] at hprod
  rw [Fin.prod_univ_eq_prod_range (fun x : ℕ ↦ Polynomial.X - Polynomial.C (ζ ^ x)) d,
    Finset.prod_eq_multiset_prod, Finset.range_val]
  simpa only [Function.comp_apply, mul_one, map_one] using hprod

/-- Over an integral domain `R`, for `0 < d` and a primitive `d`-th root of unity `ζ`,
`∏ i : Fin d, (1 - C (ζ ^ i.val) * X) = 1 - X ^ d` in `R[X]`. -/
theorem prod_one_sub_C_zeta_pow_mul_X {d : ℕ} (hd : 0 < d) {ζ : R}
    (hζ : IsPrimitiveRoot ζ d) :
    ∏ i : Fin d, (1 - Polynomial.C (ζ ^ i.val) * Polynomial.X) = 1 - Polynomial.X ^ d := by
  have hbase := congrArg (Polynomial.reflect d) (prod_X_sub_C_zeta_pow hd hζ)
  have hlhs :
      (∏ i : Fin d, (Polynomial.X - Polynomial.C (ζ ^ i.val))).reflect d =
        ∏ i : Fin d, (1 - Polynomial.C (ζ ^ i.val) * Polynomial.X) := by
    have h1 := reflect_prod_natDegree_le_one (Finset.univ : Finset (Fin d))
      (fun i : Fin d ↦ Polynomial.X - Polynomial.C (ζ ^ i.val))
      (fun i _ ↦ Polynomial.natDegree_X_sub_C_le (ζ ^ i.val))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (Finset.prod_congr rfl fun i _ ↦ reflect_one_X_sub_C (ζ ^ i.val))
  have hrhs : (Polynomial.X ^ d - (1 : R[X])).reflect d = 1 - Polynomial.X ^ d := by
    rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg Polynomial.C, Polynomial.reflect_add,
      Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl, tsub_self, pow_zero,
      Polynomial.reflect_C, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
  exact hlhs.symm.trans (hbase.trans hrhs)

/-- Over an integral domain `R`, for `0 < d` and a primitive `d`-th root of unity `ζ`,
`∏ i : Fin d, (1 - C (ζ ^ (i.val + 1)) * X) = 1 - X ^ d` in `R[X]`. -/
theorem prod_one_sub_C_zeta_pow_succ_mul_X {d : ℕ} (hd : 0 < d) {ζ : R}
    (hζ : IsPrimitiveRoot ζ d) :
    ∏ i : Fin d, (1 - Polynomial.C (ζ ^ (i.val + 1)) * Polynomial.X) = 1 - Polynomial.X ^ d := by
  rw [fin_prod_pow_succ_eq hζ.pow_eq_one fun a ↦ 1 - Polynomial.C a * Polynomial.X,
    prod_one_sub_C_zeta_pow_mul_X hd hζ]

end IsDomain

end Polynomial

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

private lemma coe_prod_polynomial {ι : Type*} (s : Finset ι) (f : ι → Polynomial R) :
    ((∏ i ∈ s, f i : Polynomial R) : PowerSeries R) = ∏ i ∈ s, (f i : PowerSeries R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.prod_insert hat, Finset.prod_insert hat, Polynomial.coe_mul, ih]

private lemma coeff_X_pow_mul_of_lt (f : PowerSeries R) {d n : ℕ} (hn : n < d) :
    (PowerSeries.X ^ d * f).coeff n = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  have hsum : uv.1 + uv.2 = n := Finset.mem_antidiagonal.mp huv
  rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]

/-- Over any commutative ring `R` and `0 < d`, multiplying `1 - X ^ d` on the right by the periodic
indicator series `∑_{d ∣ n} X ^ n` yields `1` in `PowerSeries R`. -/
theorem one_sub_X_pow_mul_mk_dvd_eq_one {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) *
      PowerSeries.mk (fun n ↦ if d ∣ n then (1 : R) else 0) = 1 := by
  set D : PowerSeries R := PowerSeries.mk fun n ↦ if d ∣ n then (1 : R) else 0
  ext n
  rw [sub_mul, one_mul, _root_.map_sub, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_X_pow_mul_of_lt D hd, sub_zero, PowerSeries.coeff_mk, ite_eq_left (dvd_zero d),
      ite_eq_left rfl]
  · rw [ite_eq_right hn.ne']
    rcases lt_or_ge n d with hlt | hge
    · rw [coeff_X_pow_mul_of_lt D hlt, sub_zero, PowerSeries.coeff_mk,
        ite_eq_right (Nat.not_dvd_of_pos_of_lt hn hlt)]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp [Nat.dvd_add_self_right]

/-- Over any commutative ring `R` and `0 < d`, multiplying the periodic indicator series
`∑_{d ∣ n} X ^ n` on the right by `1 - X ^ d` yields `1` in `PowerSeries R`. -/
theorem mk_dvd_mul_one_sub_X_pow_eq_one {d : ℕ} (hd : 0 < d) :
    PowerSeries.mk (fun n ↦ if d ∣ n then (1 : R) else 0) *
      (1 - PowerSeries.X ^ d) = 1 := by
  rw [mul_comm, one_sub_X_pow_mul_mk_dvd_eq_one hd]

end CommRing

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, for `0 < d` and a primitive `d`-th root of unity `ζ`,
`∏ i : Fin d, (1 - C (ζ ^ i.val) * X) = 1 - X ^ d` in `PowerSeries R`. -/
theorem prod_one_sub_C_zeta_pow_mul_X {d : ℕ} (hd : 0 < d) {ζ : R}
    (hζ : IsPrimitiveRoot ζ d) :
    ∏ i : Fin d, (1 - PowerSeries.C (ζ ^ i.val) * PowerSeries.X) = 1 - PowerSeries.X ^ d := by
  have h := congrArg (fun p : Polynomial R ↦ (p : PowerSeries R))
    (Polynomial.prod_one_sub_C_zeta_pow_mul_X hd hζ)
  simpa only [coe_prod_polynomial, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] using h

/-- Over an integral domain `R`, for `0 < d` and a primitive `d`-th root of unity `ζ`,
`∏ i : Fin d, (1 - C (ζ ^ (i.val + 1)) * X) = 1 - X ^ d` in `PowerSeries R`. -/
theorem prod_one_sub_C_zeta_pow_succ_mul_X {d : ℕ} (hd : 0 < d) {ζ : R}
    (hζ : IsPrimitiveRoot ζ d) :
    ∏ i : Fin d, (1 - PowerSeries.C (ζ ^ (i.val + 1)) * PowerSeries.X) =
      1 - PowerSeries.X ^ d := by
  rw [fin_prod_pow_succ_eq hζ.pow_eq_one fun a ↦ 1 - PowerSeries.C a * PowerSeries.X,
    prod_one_sub_C_zeta_pow_mul_X hd hζ]

end IsDomain

end PowerSeries

/-! ### Power-sum and complete symmetric evaluations at roots of unity -/

namespace MvPolynomial

section CommRing

variable {R : Type*} [CommRing R]

private lemma coeff_coe_mul_mk_dvd_eq_coeff_mod {d : ℕ} (hd : 0 < d) {P : Polynomial R}
    (hP : P.natDegree < d) (n : ℕ) :
    ((P : PowerSeries R) *
        PowerSeries.mk (fun k ↦ if d ∣ k then (1 : R) else 0)).coeff n =
      P.coeff (n % d) := by
  rw [PowerSeries.coeff_mul]
  have hmem : (n % d, d * (n / d)) ∈ Finset.antidiagonal n := by
    rw [Finset.mem_antidiagonal, add_comm]
    exact Nat.div_add_mod n d
  rw [Finset.sum_eq_single (n % d, d * (n / d))]
  · rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, ite_eq_left (dvd_mul_right d (n / d)), mul_one]
  · intro uv huv hne
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
    split_ifs with hdvd
    · rcases hdvd with ⟨q, hq⟩
      rcases lt_or_ge uv.1 d with hlt | hge
      · exfalso
        apply hne
        have hsum : uv.1 + d * q = d * (n / d) + n % d := by
          rw [← hq, Finset.mem_antidiagonal.mp huv]
          exact (Nat.div_add_mod n d).symm
        have hmod : n % d < d := Nat.mod_lt n hd
        have hq_eq : q = n / d := by
          rcases lt_trichotomy q (n / d) with hql | hqe | hqg
          · have hle : d * (q + 1) ≤ d * (n / d) := Nat.mul_le_mul_left d hql
            rw [mul_add, mul_one] at hle
            omega
          · exact hqe
          · have hle : d * (n / d + 1) ≤ d * q := Nat.mul_le_mul_left d hqg
            rw [mul_add, mul_one] at hle
            omega
        subst hq_eq
        exact Prod.ext (by omega) hq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hP hge), zero_mul]
    · rw [mul_zero]
  · intro hnot
    exact absurd hmem hnot

private lemma natDegree_prod_Ico_one_sub_lt {d m : ℕ} (hm : m < d) (ζ : R) :
    (∏ j ∈ Finset.Ico (m + 1) d, (1 - Polynomial.C (ζ ^ j) * Polynomial.X)).natDegree < d := by
  have hone : ∀ j : ℕ, (1 - Polynomial.C (ζ ^ j) * Polynomial.X).natDegree ≤ 1 := by
    intro j
    calc (1 - Polynomial.C (ζ ^ j) * Polynomial.X).natDegree
        ≤ max (1 : Polynomial R).natDegree (Polynomial.C (ζ ^ j) * Polynomial.X).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max 0 ((Polynomial.C (ζ ^ j)).natDegree + Polynomial.X.natDegree) := by
          rw [Polynomial.natDegree_one]
          exact max_le_max le_rfl Polynomial.natDegree_mul_le
      _ ≤ max 0 (0 + 1) := by
          rw [Polynomial.natDegree_C]
          exact max_le_max le_rfl (Nat.add_le_add_left Polynomial.natDegree_X_le 0)
      _ = 1 := by simp
  calc (∏ j ∈ Finset.Ico (m + 1) d, (1 - Polynomial.C (ζ ^ j) * Polynomial.X)).natDegree
      ≤ ∑ j ∈ Finset.Ico (m + 1) d, (1 - Polynomial.C (ζ ^ j) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le (Finset.Ico (m + 1) d)
          (fun j ↦ 1 - Polynomial.C (ζ ^ j) * Polynomial.X)
    _ ≤ ∑ _j ∈ Finset.Ico (m + 1) d, 1 :=
        Finset.sum_le_sum (f := fun j ↦ (1 - Polynomial.C (ζ ^ j) * Polynomial.X).natDegree)
          fun j _ ↦ hone j
    _ = d - (m + 1) := by simp
    _ < d := by omega

/-- Over any commutative ring `R`, if `ζ` is a primitive `d`-th root of unity and `d ∣ n`, then
evaluating `MvPolynomial.psum (Fin d) ℤ n` at `i ↦ ζ ^ i.val` gives `(d : R)`. -/
theorem aeval_psum_zeta_pow_of_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {n : ℕ} (hn : d ∣ n) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.psum (Fin d) ℤ n) = (d : R) := by
  rw [MvPolynomial.psum, map_sum]
  have hterm : ∀ i : Fin d,
      (MvPolynomial.aeval (fun j : Fin d ↦ ζ ^ j.val))
        ((MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ n) = 1 := by
    intro i
    rw [map_pow, MvPolynomial.aeval_X, ← pow_mul, mul_comm, pow_mul,
      (hζ.pow_eq_one_iff_dvd n).mpr hn, one_pow]
  simp [hterm]

/-- Over any commutative ring `R`, if `ζ` is a primitive `d`-th root of unity and `d ∣ n`, then
evaluating `MvPolynomial.psum (Fin d) ℤ n` at `i ↦ ζ ^ (i.val + 1)` gives `(d : R)`. -/
theorem aeval_psum_zeta_pow_succ_of_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {n : ℕ} (hn : d ∣ n) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ (i.val + 1)) (MvPolynomial.psum (Fin d) ℤ n) =
      (d : R) := by
  rw [MvPolynomial.psum, map_sum]
  simp only [map_pow, MvPolynomial.aeval_X]
  rw [fin_sum_pow_succ_eq hζ.pow_eq_one fun a ↦ a ^ n]
  simpa only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X] using
    aeval_psum_zeta_pow_of_dvd hζ hn

end CommRing

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, evaluating the degree-`n` power sum `MvPolynomial.psum (Fin d) ℤ n`
at `(1, ζ, …, ζ ^ (d - 1))` for a primitive `d`-th root of unity `ζ` yields `(d : R)` if `d ∣ n`
and `0` otherwise. -/
theorem aeval_psum_zeta_pow {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d) (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.psum (Fin d) ℤ n) =
      if d ∣ n then (d : R) else 0 := by
  split_ifs with hdvd
  · exact aeval_psum_zeta_pow_of_dvd hζ hdvd
  · rw [MvPolynomial.psum, map_sum]
    simp only [map_pow, MvPolynomial.aeval_X]
    have hcomm : ∀ i : Fin d, (ζ ^ i.val) ^ n = (ζ ^ n) ^ i.val := fun i ↦ by
      rw [← pow_mul, mul_comm, pow_mul]
    simp_rw [hcomm, Fin.sum_univ_eq_sum_range]
    have hne : ζ ^ n - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h1 ↦ hdvd ((hζ.pow_eq_one_iff_dvd n).mp h1)
    refine (mul_eq_zero.mp ?_).resolve_left hne
    rw [mul_geom_sum, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

/-- Over an integral domain `R`, if `ζ` is a primitive `d`-th root of unity and `¬ d ∣ n`, then
evaluating `MvPolynomial.psum (Fin d) ℤ n` at `i ↦ ζ ^ i.val` gives `0`. -/
theorem aeval_psum_zeta_pow_of_not_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {n : ℕ} (hn : ¬ d ∣ n) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.psum (Fin d) ℤ n) = 0 := by
  rw [aeval_psum_zeta_pow hζ n, ite_eq_right hn]

/-- Over an integral domain `R`, evaluating the degree-`n` power sum `MvPolynomial.psum (Fin d) ℤ n`
at `(ζ, ζ ^ 2, …, ζ ^ d)` for a primitive `d`-th root of unity `ζ` yields `(d : R)` if `d ∣ n` and
`0` otherwise. -/
theorem aeval_psum_zeta_pow_succ {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d) (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ (i.val + 1)) (MvPolynomial.psum (Fin d) ℤ n) =
      if d ∣ n then (d : R) else 0 := by
  rw [MvPolynomial.psum, map_sum]
  simp only [map_pow, MvPolynomial.aeval_X]
  rw [fin_sum_pow_succ_eq hζ.pow_eq_one fun a ↦ a ^ n]
  simpa only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X] using
    aeval_psum_zeta_pow hζ n

/-- Over an integral domain `R`, if `ζ` is a primitive `d`-th root of unity and `¬ d ∣ n`, then
evaluating `MvPolynomial.psum (Fin d) ℤ n` at `i ↦ ζ ^ (i.val + 1)` gives `0`. -/
theorem aeval_psum_zeta_pow_succ_of_not_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {n : ℕ} (hn : ¬ d ∣ n) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ (i.val + 1)) (MvPolynomial.psum (Fin d) ℤ n) = 0 := by
  rw [aeval_psum_zeta_pow_succ hζ n, ite_eq_right hn]

/-! ### Full-orbit specialization of `MvPolynomial.hsymm` -/

/-- Over an integral domain `R`, evaluating `MvPolynomial.hsymm (Fin d) ℤ n` at
`(1, ζ, …, ζ ^ (d - 1))` for a primitive `d`-th root of unity `ζ` yields `1` if `d ∣ n` and `0`
otherwise. -/
theorem aeval_hsymm_zeta_pow {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d) (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.hsymm (Fin d) ℤ n) =
      if d ∣ n then 1 else 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [MvPolynomial.aeval_hsymm_eq_multiset_hsymm]
    simp [zero_dvd_iff]
  · set H : PowerSeries R :=
      PowerSeries.mk fun k ↦
        MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.hsymm (Fin d) ℤ k) with hH_def
    set D : PowerSeries R := PowerSeries.mk fun k ↦ if d ∣ k then (1 : R) else 0 with hD_def
    have hmul : H * (1 - PowerSeries.X ^ d) = 1 := by
      rw [hH_def, TauCeti.mk_aeval_hsymm_eq_prod_mk_pow,
        ← PowerSeries.prod_one_sub_C_zeta_pow_mul_X hd hζ, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦
        TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (ζ ^ i.val)
    have hHD : H = D := by
      calc H = H * 1 := (mul_one H).symm
        _ = H * ((1 - PowerSeries.X ^ d) * D) := by
          rw [hD_def, PowerSeries.one_sub_X_pow_mul_mk_dvd_eq_one hd]
        _ = (H * (1 - PowerSeries.X ^ d)) * D := (mul_assoc _ _ _).symm
        _ = D := by rw [hmul, one_mul]
    have hcoeff := congrArg (PowerSeries.coeff n) hHD
    simpa only [hH_def, hD_def, PowerSeries.coeff_mk] using hcoeff

/-- Over an integral domain `R`, if `ζ` is a primitive `d`-th root of unity and `d ∣ n`, then
`MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.hsymm (Fin d) ℤ n) = 1`. -/
theorem aeval_hsymm_zeta_pow_of_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {n : ℕ} (hn : d ∣ n) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.hsymm (Fin d) ℤ n) = 1 := by
  rw [aeval_hsymm_zeta_pow hζ n, ite_eq_left hn]

/-- Over an integral domain `R`, if `ζ` is a primitive `d`-th root of unity and `¬ d ∣ n`, then
`MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.hsymm (Fin d) ℤ n) = 0`. -/
theorem aeval_hsymm_zeta_pow_of_not_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {n : ℕ} (hn : ¬ d ∣ n) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ i.val) (MvPolynomial.hsymm (Fin d) ℤ n) = 0 := by
  rw [aeval_hsymm_zeta_pow hζ n, ite_eq_right hn]

/-- Over an integral domain `R`, evaluating `MvPolynomial.hsymm (Fin d) ℤ n` at
`(ζ, ζ ^ 2, …, ζ ^ d)` for a primitive `d`-th root of unity `ζ` yields `1` if `d ∣ n` and `0`
otherwise. -/
theorem aeval_hsymm_zeta_pow_succ {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d) (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ (i.val + 1)) (MvPolynomial.hsymm (Fin d) ℤ n) =
      if d ∣ n then 1 else 0 := by
  rw [MvPolynomial.aeval_hsymm_eq_multiset_hsymm, multiset_map_univ_pow_succ_eq hζ.pow_eq_one,
    ← MvPolynomial.aeval_hsymm_eq_multiset_hsymm (R := ℤ), aeval_hsymm_zeta_pow hζ n]

/-- Over an integral domain `R`, if `ζ` is a primitive `d`-th root of unity and `d ∣ n`, then
`MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ (i.val + 1)) (MvPolynomial.hsymm (Fin d) ℤ n) = 1`. -/
theorem aeval_hsymm_zeta_pow_succ_of_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {n : ℕ} (hn : d ∣ n) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ (i.val + 1)) (MvPolynomial.hsymm (Fin d) ℤ n) = 1 := by
  rw [aeval_hsymm_zeta_pow_succ hζ n, ite_eq_left hn]

/-- Over an integral domain `R`, if `ζ` is a primitive `d`-th root of unity and `¬ d ∣ n`, then
`MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ (i.val + 1)) (MvPolynomial.hsymm (Fin d) ℤ n) = 0`. -/
theorem aeval_hsymm_zeta_pow_succ_of_not_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {n : ℕ} (hn : ¬ d ∣ n) :
    MvPolynomial.aeval (fun i : Fin d ↦ ζ ^ (i.val + 1)) (MvPolynomial.hsymm (Fin d) ℤ n) = 0 := by
  rw [aeval_hsymm_zeta_pow_succ hζ n, ite_eq_right hn]

/-! ### Consecutive-power / partial-orbit specializations of `MvPolynomial.hsymm` -/

/-- **Consecutive-power prefix specialization of `MvPolynomial.hsymm`**: over an integral domain
`R`, for a primitive `d`-th root of unity `ζ` and `m < d`, evaluating
`MvPolynomial.hsymm (Fin (m + 1)) ℤ n` at `(1, ζ, …, ζ ^ m)` yields the `(n % d)`-th coefficient of
`∏ j ∈ Finset.Ico (m + 1) d, (1 - C (ζ ^ j) * X)`. -/
theorem aeval_hsymm_zeta_pow_prefix {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {m : ℕ} (hm : m < d) (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin (m + 1) ↦ ζ ^ i.val)
        (MvPolynomial.hsymm (Fin (m + 1)) ℤ n) =
      (∏ j ∈ Finset.Ico (m + 1) d, (1 - Polynomial.C (ζ ^ j) * Polynomial.X)).coeff (n % d) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hm
  set P : Polynomial R :=
    ∏ j ∈ Finset.Ico (m + 1) d, (1 - Polynomial.C (ζ ^ j) * Polynomial.X) with hP_def
  set H : PowerSeries R :=
    PowerSeries.mk fun k ↦
      MvPolynomial.aeval (fun i : Fin (m + 1) ↦ ζ ^ i.val)
        (MvPolynomial.hsymm (Fin (m + 1)) ℤ k) with hH_def
  set D : PowerSeries R := PowerSeries.mk fun k ↦ if d ∣ k then (1 : R) else 0 with hD_def
  have hsplit :
      (1 - PowerSeries.X ^ d : PowerSeries R) =
        (∏ i ∈ Finset.range (m + 1), (1 - PowerSeries.C (ζ ^ i) * PowerSeries.X)) *
          (P : PowerSeries R) := by
    rw [← PowerSeries.prod_one_sub_C_zeta_pow_mul_X hd hζ,
      Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ 1 - PowerSeries.C (ζ ^ i) * PowerSeries.X) d,
      ← Finset.prod_range_mul_prod_Ico _ hm]
    congr 1
    simp [hP_def, PowerSeries.coe_prod_polynomial, Polynomial.coe_sub, Polynomial.coe_mul]
  have hmul : H * (1 - PowerSeries.X ^ d) = (P : PowerSeries R) := by
    rw [hH_def, TauCeti.mk_aeval_hsymm_eq_prod_mk_pow,
      Fin.prod_univ_eq_prod_range
        (fun i : ℕ ↦ PowerSeries.mk fun k ↦ (ζ ^ i) ^ k) (m + 1),
      hsplit, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hone :
        ∏ i ∈ Finset.range (m + 1),
          ((PowerSeries.mk fun k ↦ (ζ ^ i) ^ k) *
            (1 - PowerSeries.C (ζ ^ i) * PowerSeries.X)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (ζ ^ i)
    rw [hone, one_mul]
  have hH : H = (P : PowerSeries R) * D := by
    calc H = H * 1 := (mul_one H).symm
      _ = H * ((1 - PowerSeries.X ^ d) * D) := by
        rw [hD_def, PowerSeries.one_sub_X_pow_mul_mk_dvd_eq_one hd]
      _ = (H * (1 - PowerSeries.X ^ d)) * D := (mul_assoc _ _ _).symm
      _ = (P : PowerSeries R) * D := by rw [hmul]
  have hcoeff := congrArg (PowerSeries.coeff n) hH
  rw [hH_def, PowerSeries.coeff_mk, hD_def,
    coeff_coe_mul_mk_dvd_eq_coeff_mod hd (by rw [hP_def]; exact natDegree_prod_Ico_one_sub_lt hm ζ)
      n] at hcoeff
  exact hcoeff

/-- Over an integral domain `R`, for a primitive `d`-th root of unity `ζ`, `m < d`, and `d ∣ n`,
evaluating `MvPolynomial.hsymm (Fin (m + 1)) ℤ n` at `(1, ζ, …, ζ ^ m)` gives `1`. -/
theorem aeval_hsymm_zeta_pow_prefix_of_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {m : ℕ} (hm : m < d) {n : ℕ} (hn : d ∣ n) :
    MvPolynomial.aeval (fun i : Fin (m + 1) ↦ ζ ^ i.val)
        (MvPolynomial.hsymm (Fin (m + 1)) ℤ n) = 1 := by
  rw [aeval_hsymm_zeta_pow_prefix hζ hm n, Nat.mod_eq_zero_of_dvd hn,
    ← Polynomial.constantCoeff_apply, map_prod]
  exact Finset.prod_eq_one fun j _ ↦ by simp

/-- **Consecutive-power suffix specialization of `MvPolynomial.hsymm`**: over an integral domain
`R`, for a primitive `d`-th root of unity `ζ` and `1 ≤ l ≤ d`, evaluating
`MvPolynomial.hsymm (Fin (d - l + 1)) ℤ n` at `(ζ ^ l, ζ ^ (l + 1), …, ζ ^ d)` yields `ζ ^ (l * n)`
times the `(n % d)`-th coefficient of `∏ j ∈ Finset.Ico (d - l + 1) d, (1 - C (ζ ^ j) * X)`. -/
theorem aeval_hsymm_zeta_pow_suffix {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ d) (n : ℕ) :
    MvPolynomial.aeval (fun i : Fin (d - l + 1) ↦ ζ ^ (l + i.val))
        (MvPolynomial.hsymm (Fin (d - l + 1)) ℤ n) =
      ζ ^ (l * n) *
        (∏ j ∈ Finset.Ico (d - l + 1) d, (1 - Polynomial.C (ζ ^ j) * Polynomial.X)).coeff
          (n % d) := by
  have hshift :
      (Finset.univ.val.map fun i : Fin (d - l + 1) ↦ ζ ^ (l + i.val)) =
        (Finset.univ.val.map fun i : Fin (d - l + 1) ↦ ζ ^ i.val).map (ζ ^ l • ·) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp [pow_add, smul_eq_mul]
  rw [MvPolynomial.aeval_hsymm_eq_multiset_hsymm, hshift, Multiset.pow_smul_hsymm, smul_eq_mul,
    ← pow_mul, ← MvPolynomial.aeval_hsymm_eq_multiset_hsymm (R := ℤ),
    aeval_hsymm_zeta_pow_prefix hζ (by omega : d - l < d) n]

/-- Over an integral domain `R`, for a primitive `d`-th root of unity `ζ`, `1 ≤ l ≤ d`, and `d ∣ n`,
evaluating `MvPolynomial.hsymm (Fin (d - l + 1)) ℤ n` at `(ζ ^ l, ζ ^ (l + 1), …, ζ ^ d)` gives
`1`. -/
theorem aeval_hsymm_zeta_pow_suffix_of_dvd {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ d) {n : ℕ} (hn : d ∣ n) :
    MvPolynomial.aeval (fun i : Fin (d - l + 1) ↦ ζ ^ (l + i.val))
        (MvPolynomial.hsymm (Fin (d - l + 1)) ℤ n) = 1 := by
  rw [aeval_hsymm_zeta_pow_suffix hζ hl₁ hl₂ n, mul_comm l n, pow_mul,
    (hζ.pow_eq_one_iff_dvd n).mpr hn, one_pow, one_mul,
    ← aeval_hsymm_zeta_pow_prefix hζ (by omega : d - l < d) n,
    aeval_hsymm_zeta_pow_prefix_of_dvd hζ (by omega : d - l < d) hn]

end IsDomain

/-! ### Domain-sharpness witnesses in `ZMod 8` -/

section Witnesses

/-- In the non-domain `ZMod 8`, the element `3` has exact multiplicative order `2` and is therefore
a primitive `2`-nd root of unity. -/
theorem isPrimitiveRoot_three_zmod_eight : IsPrimitiveRoot (3 : ZMod 8) 2 := by
  refine IsPrimitiveRoot.mk_of_lt (3 : ZMod 8) (by decide) (by decide) fun l hl0 hl2 ↦ ?_
  have hl1 : l = 1 := by omega
  subst hl1
  decide

/-- In `ZMod 8`, evaluating `h_2` at the powers `(3 ^ 1, 3 ^ 2) = (3, 1)` of the primitive `2`-nd
root of unity `3` gives `5`. -/
theorem aeval_hsymm_three_zmod_eight_eq_five :
    MvPolynomial.aeval (fun i : Fin 2 ↦ (3 : ZMod 8) ^ (i.val + 1))
      (MvPolynomial.hsymm (Fin 2) ℤ 2) = 5 := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, MvPolynomial.map_hsymm,
    TauCeti.eval_hsymm_fin_two]
  decide

/-- Sharpness of `[IsDomain R]` in `aeval_hsymm_zeta_pow_succ_of_dvd`: in `ZMod 8`, `3` is a
primitive `2`-nd root of unity and `2 ∣ 2`, yet `h_2(3 ^ 1, 3 ^ 2) = 5 ≠ 1`. -/
theorem aeval_hsymm_three_zmod_eight_ne_one :
    MvPolynomial.aeval (fun i : Fin 2 ↦ (3 : ZMod 8) ^ (i.val + 1))
      (MvPolynomial.hsymm (Fin 2) ℤ 2) ≠ 1 := by
  rw [aeval_hsymm_three_zmod_eight_eq_five]
  decide

end Witnesses

end MvPolynomial

/-! ### Multiset and `nthRoots` bridges for full-orbit `hsymm` -/

namespace Multiset

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, `PaperLib.Multiset.hsymm` on the multiset `{1, ζ, …, ζ ^ (d - 1)}`
of powers of a primitive `d`-th root of unity `ζ` equals `1` if `d ∣ n` and `0` otherwise. -/
theorem hsymm_map_univ_zeta_pow {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d) (n : ℕ) :
    Multiset.hsymm ((Finset.univ : Finset (Fin d)).val.map fun i : Fin d ↦ ζ ^ i.val) n =
      if d ∣ n then 1 else 0 := by
  rw [← MvPolynomial.aeval_hsymm_eq_multiset_hsymm (R := ℤ),
    MvPolynomial.aeval_hsymm_zeta_pow hζ n]

/-- Over an integral domain `R`, `PaperLib.Multiset.hsymm` on the multiset `{ζ, ζ ^ 2, …, ζ ^ d}` of
shifted powers of a primitive `d`-th root of unity `ζ` equals `1` if `d ∣ n` and `0` otherwise. -/
theorem hsymm_map_univ_zeta_pow_succ {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d) (n : ℕ) :
    Multiset.hsymm
        ((Finset.univ : Finset (Fin d)).val.map fun i : Fin d ↦ ζ ^ (i.val + 1)) n =
      if d ∣ n then 1 else 0 := by
  rw [← MvPolynomial.aeval_hsymm_eq_multiset_hsymm (R := ℤ),
    MvPolynomial.aeval_hsymm_zeta_pow_succ hζ n]

/-- Over an integral domain `R`, `PaperLib.Multiset.hsymm` on
`(_root_.Multiset.range d).map (ζ ^ ·)` for a primitive `d`-th root of unity `ζ` equals `1` if
`d ∣ n` and `0` otherwise. -/
theorem hsymm_map_range_zeta_pow {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d) (n : ℕ) :
    Multiset.hsymm ((_root_.Multiset.range d).map (ζ ^ ·)) n = if d ∣ n then 1 else 0 := by
  rw [← multiset_map_univ_fin_apply d (ζ ^ ·), hsymm_map_univ_zeta_pow hζ n]

end IsDomain

end Multiset

namespace Polynomial

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R` containing a primitive `d`-th root of unity `ζ`,
`PaperLib.Multiset.hsymm` on `_root_.Polynomial.nthRoots d (1 : R)` equals `1` if `d ∣ n` and `0`
otherwise. -/
theorem hsymm_nthRoots_one {d : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ d) (n : ℕ) :
    Multiset.hsymm (_root_.Polynomial.nthRoots d (1 : R)) n = if d ∣ n then 1 else 0 := by
  rw [hζ.nthRoots_eq (one_pow d)]
  simpa only [mul_one] using Multiset.hsymm_map_range_zeta_pow hζ n

end IsDomain

end Polynomial

end PaperLib
