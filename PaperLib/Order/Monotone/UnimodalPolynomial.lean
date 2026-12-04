/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unimodal Polynomials and Andrews' Product Theorem

This module develops bounded-degree and intrinsic unimodality of univariate polynomials `p : R[X]`
over preordered and partially ordered semirings and rings, midpoint monotonicity criteria for
palindromic polynomials, unimodality of geometric polynomials, and Andrews' product theorem on the
multiplicative closure of coefficientwise nonnegative palindromic unimodal polynomials, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Bounded-degree and intrinsic unimodality (`Polynomial.IsUnimodalAt`, `Polynomial.IsUnimodal`)**:
  characterizations via explicit mode indices `t ≤ d` (`isUnimodalAt_iff_exists_le`) and adjacent
  coefficient steps (`isUnimodalAt_iff_exists_adjacent`), zero-padding equivalence when
  `∀ i, 0 ≤ p.coeff i` and `p.natDegree ≤ d` (`isUnimodalAt_iff_isUnimodal_of_natDegree_le`), and
  invariance under order-reflecting ring homomorphisms and canonical casts `ℕ[X] → S[X]` and
  `ℤ[X] → S[X]` (`isUnimodalAt_map_iff`, `isUnimodal_map_iff`,
  `isUnimodalAt_map_natCastRingHom`, `isUnimodal_map_natCastRingHom`,
  `isUnimodalAt_map_intCastRingHom`, `isUnimodal_map_intCastRingHom`).
- **Palindromic midpoint criteria and geometric polynomials**: scalar-multiplication and power
  closure (`IsPalindromicAt.smul`, `IsPalindromicAt.pow`) extending
  `PaperLib.Polynomial.IsPalindromicAt`, midpoint monotonicity criteria showing that a polynomial
  palindromic at `d` is unimodal at `d` if and only if its coefficients are nondecreasing on
  `{0, …, d / 2}` with canonical mode `d / 2` (`IsPalindromicAt.isModeOfFin_half`,
  `IsPalindromicAt.isUnimodalAt_iff_forall_le_half`,
  `IsPalindromicAt.isUnimodalAt_iff_monotoneOn_half`), the equivalence with
  `PaperLib.Polynomial.IsLefschetzAt` (`isLefschetzAt_iff_isUnimodalAt`), and palindromicity and
  unimodality of symmetric intervals and finite geometric sums `∑ t ∈ Finset.range ℓ, X ^ t`
  (`isUnimodalAt_symmInterval`, `isPalindromicAt_sum_range_X_pow`,
  `isUnimodalAt_sum_range_X_pow`, `isUnimodal_sum_range_X_pow`).
- **Andrews' product theorem (`IsUnimodalAt.mul_of_isPalindromicAt`,
  `IsUnimodal.mul_of_isPalindromicAt`, `andrews_unimodal_mul`, `andrews_unimodal_prod`)**:
  multiplicative closure of coefficientwise nonnegative palindromic unimodal polynomials for binary
  products over partially ordered rings and finite products over partially ordered commutative
  rings.
- **Concrete benchmarks and sharpness witnesses**: palindromicity and unimodality of
  `1 + X + X ^ 2 : ℝ[X]`, non-unimodality of `1 + 2 * X ^ 2 : ℝ[X]`, sharpness of coefficient
  nonnegativity in zero-padding transfer via `-X : ℤ[X]`, and sharpness of palindromicity in
  Andrews' theorem via `(1 + X + X ^ 2 + 5 * X ^ 3) ^ 2 : ℤ[X]`.

## Main definitions

- `Polynomial.IsUnimodalAt`, `Polynomial.IsUnimodal`: bounded-degree and intrinsic unimodality of
  univariate polynomials `p : R[X]`.

## Main results

- `Polynomial.isUnimodalAt_iff_exists_le`, `Polynomial.isUnimodalAt_iff_exists_adjacent`,
  `Polynomial.isUnimodalAt_iff_isUnimodal_of_natDegree_le`: mode characterizations and zero-padding
  transfer for unimodal polynomials.
- `Polynomial.isUnimodalAt_map_iff`, `Polynomial.isUnimodal_map_iff`,
  `Polynomial.isUnimodalAt_map_natCastRingHom`, `Polynomial.isUnimodal_map_natCastRingHom`,
  `Polynomial.isUnimodalAt_map_intCastRingHom`, `Polynomial.isUnimodal_map_intCastRingHom`:
  preservation and reflection under order-reflecting ring homomorphisms and canonical casts.
- `Polynomial.IsPalindromicAt.smul`, `Polynomial.IsPalindromicAt.pow`,
  `Polynomial.IsPalindromicAt.isModeOfFin_half`,
  `Polynomial.IsPalindromicAt.isUnimodalAt_iff_forall_le_half`,
  `Polynomial.IsPalindromicAt.isUnimodalAt_iff_monotoneOn_half`,
  `Polynomial.isLefschetzAt_iff_isUnimodalAt`: palindromic closure, midpoint monotonicity criteria,
  and equivalence with `PaperLib.Polynomial.IsLefschetzAt`.
- `Polynomial.isUnimodalAt_symmInterval`, `Polynomial.sum_range_X_pow_eq_symmInterval`,
  `Polynomial.isPalindromicAt_sum_range_X_pow`, `Polynomial.isUnimodalAt_sum_range_X_pow`,
  `Polynomial.isUnimodal_sum_range_X_pow`: palindromicity and unimodality of symmetric intervals and
  finite geometric sums.
- `Polynomial.IsUnimodalAt.mul_of_isPalindromicAt`, `Polynomial.IsUnimodal.mul_of_isPalindromicAt`,
  `Polynomial.andrews_unimodal_mul`, `Polynomial.andrews_unimodal_prod`: Andrews' product theorem in
  binary and finite-product forms.
- `Polynomial.isPalindromicAt_one_add_X_add_X_sq`, `Polynomial.isUnimodal_one_add_X_add_X_sq`,
  `Polynomial.not_isUnimodal_one_add_two_mul_X_sq`,
  `Polynomial.isUnimodal_neg_X_and_not_isUnimodalAt_two`,
  `Polynomial.exists_isUnimodal_nonneg_not_isUnimodal_sq`: concrete benchmarks and sharpness
  witnesses.

## References

- G. E. Andrews, *A Theorem on Reciprocal Polynomials with Applications to Permutations and
  Compositions*, Amer. Math. Monthly **82** (1975), 830–833,
  `doi:10.1080/00029890.1975.11993950`.
- R. P. Stanley, *Log-Concave and Unimodal Sequences in Algebra, Combinatorics, and Geometry*,
  Ann. New York Acad. Sci. **576** (1989), 500–535,
  `doi:10.1111/j.1749-6632.1989.tb16434.x`.
- F. Brenti, *Unimodal, log-concave and Pólya frequency sequences in combinatorics*, Mem. Amer.
  Math. Soc. **81** (1989), no. 413, `doi:10.1090/memo/0413`.
- F. Brenti, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry: an
  update*, Contemp. Math. **178** (1994), 71–89, `doi:10.1090/conm/178/01893`.

## Tags

unimodal polynomial, palindromic polynomial, reciprocal polynomial, Andrews product theorem,
Lefschetz polynomial, geometric polynomial
-/

public section

namespace Polynomial

open PaperLib.Polynomial

section UnimodalPreorder

variable {R : Type*} [Semiring R] [Preorder R]

/-- A polynomial $p \in R[X]$ is unimodal at degree bound $d \in \mathbb{N}$ if the finite
coefficient sequence $\mathrm{Fin}\,(d + 1) \to R$, $i \mapsto p_i$, is unimodal. -/
@[expose] def IsUnimodalAt (d : ℕ) (p : R[X]) : Prop :=
  IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i.val)

/-- Definitional equality for `Polynomial.IsUnimodalAt`. -/
lemma isUnimodalAt_def (d : ℕ) (p : R[X]) :
    p.IsUnimodalAt d = IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i.val) := by
  rfl

/-- Unfolding equivalence for `Polynomial.IsUnimodalAt`. -/
@[simp, grind =]
lemma isUnimodalAt_iff {d : ℕ} {p : R[X]} :
    p.IsUnimodalAt d ↔ IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i.val) :=
  Iff.rfl

/-- Characterization of `p.IsUnimodalAt d` via an explicit mode index $t \le d$ on natural-number
indices. -/
theorem isUnimodalAt_iff_exists_le {d : ℕ} {p : R[X]} :
    p.IsUnimodalAt d ↔
      ∃ t ≤ d, (∀ i j, i ≤ j → j ≤ t → p.coeff i ≤ p.coeff j) ∧
        (∀ i j, t ≤ i → i ≤ j → j ≤ d → p.coeff j ≤ p.coeff i) := by
  simp only [isUnimodalAt_iff, isUnimodalFin_iff, isModeOfFin_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, hmono, hanti⟩
    refine ⟨t, Nat.lt_succ_iff.mp ht, fun i j hij hjt ↦ ?_, fun i j hti hij hjd ↦ ?_⟩
    · have hj : j < d + 1 := Nat.lt_of_le_of_lt hjt ht
      have hi : i < d + 1 := Nat.lt_of_le_of_lt hij hj
      exact hmono ⟨i, hi⟩ ⟨j, hj⟩ hij hjt
    · have hj : j < d + 1 := Nat.lt_succ_of_le hjd
      have hi : i < d + 1 := Nat.lt_of_le_of_lt hij hj
      exact hanti ⟨i, hi⟩ ⟨j, hj⟩ hti hij
  · rintro ⟨t, htd, hmono, hanti⟩
    refine ⟨⟨t, Nat.lt_succ_of_le htd⟩, fun i j hij hjt ↦ hmono i.val j.val hij hjt,
      fun i j hti hij ↦ hanti i.val j.val hti hij (Nat.lt_succ_iff.mp j.isLt)⟩

/-- Adjacent-step characterization of `p.IsUnimodalAt d`: $p_i \le p_{i+1}$ for $i < t$ and
$p_{j+1} \le p_j$ for $t \le j < d$. -/
theorem isUnimodalAt_iff_exists_adjacent {d : ℕ} {p : R[X]} :
    p.IsUnimodalAt d ↔
      ∃ t ≤ d, (∀ i < t, p.coeff i ≤ p.coeff (i + 1)) ∧
        (∀ j, t ≤ j → j < d → p.coeff (j + 1) ≤ p.coeff j) := by
  simp only [isUnimodalAt_iff, isUnimodalFin_iff, isModeOfFin_iff_adjacent]
  constructor
  · rintro ⟨⟨t, ht⟩, hleft, hright⟩
    refine ⟨t, Nat.lt_succ_iff.mp ht, fun i hit ↦ ?_, fun j htj hjd ↦ ?_⟩
    · exact hleft ⟨i, hit.trans ht⟩
        (Nat.succ_lt_succ (hit.trans_le (Nat.lt_succ_iff.mp ht))) (Fin.mk_lt_mk.mpr hit)
    · exact hright ⟨j, hjd.trans (Nat.lt_succ_self d)⟩
        (Nat.succ_lt_succ hjd) (Fin.mk_le_mk.mpr htj)
  · rintro ⟨t, htd, hleft, hright⟩
    refine ⟨⟨t, Nat.lt_succ_of_le htd⟩, fun i _ hit ↦ hleft i.val (Fin.lt_def.mp hit),
      fun j hj htj ↦ hright j.val (Fin.le_def.mp htj) (Nat.succ_lt_succ_iff.mp hj)⟩

/-- A polynomial $p \in R[X]$ is unimodal if it is unimodal at its own natural degree
`p.natDegree`. -/
@[expose] def IsUnimodal (p : R[X]) : Prop :=
  p.IsUnimodalAt p.natDegree

/-- Definitional equality for `Polynomial.IsUnimodal`. -/
lemma isUnimodal_def (p : R[X]) :
    p.IsUnimodal = p.IsUnimodalAt p.natDegree := by
  rfl

/-- Unfolding equivalence for `Polynomial.IsUnimodal`. -/
@[simp, grind =]
lemma isUnimodal_iff {p : R[X]} :
    p.IsUnimodal ↔ p.IsUnimodalAt p.natDegree :=
  Iff.rfl

/-- Any ring homomorphism $\varphi : R \to S$ between preordered semirings satisfying
$\varphi(x) \le \varphi(y) \iff x \le y$ reflects and preserves `IsUnimodalAt d`. -/
theorem isUnimodalAt_map_iff {S : Type*} [Semiring S] [Preorder S] {φ : R →+* S}
    (hφ : ∀ x y : R, φ x ≤ φ y ↔ x ≤ y) {d : ℕ} {p : R[X]} :
    (p.map φ).IsUnimodalAt d ↔ p.IsUnimodalAt d := by
  simp only [isUnimodalAt_iff_exists_le, coeff_map, hφ]

end UnimodalPreorder

section UnimodalPartialOrder

variable {R : Type*} [Semiring R] [PartialOrder R]

/-- Zero-padding transfer: if $p \in R[X]$ has nonnegative coefficients and
$\mathrm{natDegree}(p) \le d$, then $p$ is unimodal at degree bound $d$ if and only if $p$ is
unimodal. -/
theorem isUnimodalAt_iff_isUnimodal_of_natDegree_le {p : R[X]} {d : ℕ}
    (hp : ∀ i, 0 ≤ p.coeff i) (hd : p.natDegree ≤ d) :
    p.IsUnimodalAt d ↔ p.IsUnimodal := by
  rw [isUnimodal_def, isUnimodalAt_iff_exists_le, isUnimodalAt_iff_exists_le]
  constructor
  · rintro ⟨k, -, hmono, hanti⟩
    rcases le_or_gt k p.natDegree with hkn | hnk
    · exact ⟨k, hkn, hmono, fun i j hki hij hjn ↦ hanti i j hki hij (hjn.trans hd)⟩
    · have hk0 : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hnk
      have hall : ∀ m ≤ p.natDegree, p.coeff m = 0 := fun m hm ↦
        le_antisymm (hk0 ▸ hmono m k (hm.trans hnk.le) le_rfl) (hp m)
      refine ⟨0, Nat.zero_le _, fun i j hij hj0 ↦ ?_, fun i j _ hij hjn ↦ ?_⟩
      · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj0
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
        exact le_rfl
      · rw [hall j hjn, hall i (hij.trans hjn)]
  · rintro ⟨t, htn, hmono, hanti⟩
    refine ⟨t, htn.trans hd, hmono, fun i j hti hij _ ↦ ?_⟩
    rcases le_or_gt j p.natDegree with hjn | hnj
    · exact hanti i j hti hij hjn
    · rw [coeff_eq_zero_of_natDegree_lt hnj]
      exact hp i

/-- Any order-reflecting ring homomorphism $\varphi : R \to S$ from a partially ordered semiring
into a preordered semiring reflects and preserves intrinsic unimodality `IsUnimodal`. -/
theorem isUnimodal_map_iff {S : Type*} [Semiring S] [Preorder S] {φ : R →+* S}
    (hφ : ∀ x y : R, φ x ≤ φ y ↔ x ≤ y) {p : R[X]} :
    (p.map φ).IsUnimodal ↔ p.IsUnimodal := by
  have hinj : Function.Injective φ := fun x y hxy ↦
    le_antisymm ((hφ x y).mp hxy.le) ((hφ y x).mp hxy.ge)
  rw [isUnimodal_def, isUnimodal_def, natDegree_map_eq_of_injective hinj,
    isUnimodalAt_map_iff hφ]

end UnimodalPartialOrder

section CastInvariance

/-- Mapping $p \in \mathbb{N}[X]$ along `Nat.castRingHom S` into any characteristic-zero ordered
semiring $S$ (such as $\mathbb{R}$) preserves and reflects `IsUnimodalAt d`. -/
theorem isUnimodalAt_map_natCastRingHom {S : Type*} [Semiring S] [PartialOrder S]
    [IsOrderedRing S] [CharZero S] {d : ℕ} {p : ℕ[X]} :
    (p.map (Nat.castRingHom S)).IsUnimodalAt d ↔ p.IsUnimodalAt d :=
  isUnimodalAt_map_iff fun _ _ ↦ Nat.cast_le

/-- Mapping $p \in \mathbb{N}[X]$ along `Nat.castRingHom S` into any characteristic-zero ordered
semiring $S$ (such as $\mathbb{R}$) preserves and reflects `IsUnimodal`. -/
theorem isUnimodal_map_natCastRingHom {S : Type*} [Semiring S] [PartialOrder S]
    [IsOrderedRing S] [CharZero S] {p : ℕ[X]} :
    (p.map (Nat.castRingHom S)).IsUnimodal ↔ p.IsUnimodal :=
  isUnimodal_map_iff fun _ _ ↦ Nat.cast_le

/-- Mapping $p \in \mathbb{Z}[X]$ along `Int.castRingHom S` into any nontrivial ordered ring $S$
(such as $\mathbb{R}$) preserves and reflects `IsUnimodalAt d`. -/
theorem isUnimodalAt_map_intCastRingHom {S : Type*} [Ring S] [PartialOrder S]
    [IsOrderedRing S] [Nontrivial S] {d : ℕ} {p : ℤ[X]} :
    (p.map (Int.castRingHom S)).IsUnimodalAt d ↔ p.IsUnimodalAt d :=
  isUnimodalAt_map_iff fun _ _ ↦ Int.cast_le

/-- Mapping $p \in \mathbb{Z}[X]$ along `Int.castRingHom S` into any nontrivial ordered ring $S$
(such as $\mathbb{R}$) preserves and reflects `IsUnimodal`. -/
theorem isUnimodal_map_intCastRingHom {S : Type*} [Ring S] [PartialOrder S]
    [IsOrderedRing S] [Nontrivial S] {p : ℤ[X]} :
    (p.map (Int.castRingHom S)).IsUnimodal ↔ p.IsUnimodal :=
  isUnimodal_map_iff fun _ _ ↦ Int.cast_le

end CastInvariance

section PalindromicClosure

variable {R : Type*} [Semiring R]

/-- Scalar multiplication preserves `IsPalindromicAt d`. -/
theorem IsPalindromicAt.smul {S : Type*} [SMulZeroClass S R] {d : ℕ} {p : R[X]} (c : S)
    (hp : IsPalindromicAt d p) : IsPalindromicAt d (c • p) := by
  rw [isPalindromicAt_iff_coeff]
  exact ⟨(natDegree_smul_le c p).trans hp.natDegree_le,
    fun i hi ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, hp.coeff_sub hi]⟩

/-- The $n$-th power of a polynomial palindromic at formal degree $d$ is palindromic at $n d$. -/
theorem IsPalindromicAt.pow {d : ℕ} {p : R[X]} (hp : IsPalindromicAt d p) (n : ℕ) :
    IsPalindromicAt (n * d) (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    exact PaperLib.Polynomial.IsPalindromicAt.one_zero
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hp

end PalindromicClosure

section PalindromicUnimodal

variable {R : Type*} [Semiring R] [Preorder R]

/-- If $p \in R[X]$ is palindromic at $d$ and has nondecreasing coefficients on
$\{0, \dots, \lfloor d / 2 \rfloor\}$, then $\lfloor d / 2 \rfloor \in \mathrm{Fin}\,(d + 1)$ is a
canonical mode of $(p_0, \dots, p_d)$. -/
theorem IsPalindromicAt.isModeOfFin_half {d : ℕ} {p : R[X]} (hp : IsPalindromicAt d p)
    (hmono : ∀ i j, i ≤ j → j ≤ d / 2 → p.coeff i ≤ p.coeff j) :
    IsModeOfFin (fun i : Fin (d + 1) ↦ p.coeff i.val)
      ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩ := by
  rw [isModeOfFin_iff]
  refine ⟨fun i j hij hjk ↦ hmono i.val j.val hij hjk, fun i j hki hij ↦ ?_⟩
  have hjd : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
  have hid : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
  have hki' : d / 2 ≤ i.val := hki
  have hij' : i.val ≤ j.val := hij
  rcases le_or_gt (d - i.val) (d / 2) with hdi | hdi
  · rw [← hp.coeff_sub hjd, ← hp.coeff_sub hid]
    exact hmono (d - j.val) (d - i.val) (Nat.sub_le_sub_left hij' d) hdi
  · obtain hEq | hlt := eq_or_lt_of_le hij'
    · rw [hEq]
    · rw [← hp.coeff_sub hjd]
      exact hmono (d - j.val) i.val (by omega) (by omega)

/-- Explicit quantifier form of midpoint monotonicity for palindromic polynomials:
when `IsPalindromicAt d p`, `p.IsUnimodalAt d` holds if and only if $p_i \le p_j$ for all
$0 \le i \le j \le \lfloor d / 2 \rfloor$. -/
theorem IsPalindromicAt.isUnimodalAt_iff_forall_le_half {d : ℕ} {p : R[X]}
    (hp : IsPalindromicAt d p) :
    p.IsUnimodalAt d ↔ ∀ i j, i ≤ j → j ≤ d / 2 → p.coeff i ≤ p.coeff j := by
  constructor
  · intro hu
    have hm : IsModeOfFin (fun i : Fin (d + 1) ↦ p.coeff i.val)
        ⟨d / 2, Nat.lt_succ_of_le (Nat.div_le_self d 2)⟩ :=
      (PaperLib.isUnimodalFin_iff_isModeOfFin_half_of_rev hp.coeff_fin_rev).mp
        (isUnimodalAt_iff.mp hu)
    intro i j hij hj
    exact hm.mono_left (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) hij hj
  · intro hmono
    exact isUnimodalAt_iff.mpr
      (isUnimodalFin_iff.mpr ⟨_, IsPalindromicAt.isModeOfFin_half hp hmono⟩)

/-- Midpoint monotonicity characterization: a polynomial $p \in R[X]$ satisfying
`IsPalindromicAt d p` is `IsUnimodalAt d` if and only if `p.coeff` is `MonotoneOn` the lower half
`Set.Iic (d / 2)`. -/
theorem IsPalindromicAt.isUnimodalAt_iff_monotoneOn_half {d : ℕ} {p : R[X]}
    (hp : IsPalindromicAt d p) :
    p.IsUnimodalAt d ↔ MonotoneOn p.coeff (Set.Iic (d / 2)) := by
  rw [IsPalindromicAt.isUnimodalAt_iff_forall_le_half hp]
  refine ⟨fun h i _ j hj hij ↦ h i j hij hj, fun h i j hij hj ↦ h (hij.trans hj) hj hij⟩

/-- Characterization of `PaperLib.Polynomial.IsLefschetzAt` in terms of `IsPalindromicAt`,
coefficient nonnegativity, and `IsUnimodalAt`. -/
theorem isLefschetzAt_iff_isUnimodalAt {d : ℕ} {p : R[X]} :
    IsLefschetzAt d p ↔
      IsPalindromicAt d p ∧ (∀ k : ℕ, 0 ≤ p.coeff k) ∧ p.IsUnimodalAt d := by
  rw [isLefschetzAt_iff, isUnimodalAt_iff]

end PalindromicUnimodal

section GeometricPolynomials

/-- Over any preordered semiring satisfying $0 \le 1$, every symmetric interval polynomial
`symmInterval R d k` is unimodal at degree bound $d$. -/
theorem isUnimodalAt_symmInterval (R : Type*) [Semiring R] [Preorder R] [ZeroLEOneClass R]
    (d k : ℕ) : (symmInterval R d k).IsUnimodalAt d := by
  rw [IsPalindromicAt.isUnimodalAt_iff_forall_le_half (isPalindromicAt_symmInterval R d k)]
  intro i j hij hj
  rw [coeff_symmInterval, coeff_symmInterval]
  have hi_iff : (k ≤ i ∧ i ≤ d - k) ↔ k ≤ i := by omega
  have hj_iff : (k ≤ j ∧ j ≤ d - k) ↔ k ≤ j := by omega
  simp only [hi_iff, hj_iff]
  split_ifs with hki hkj
  · exact le_rfl
  · exact absurd (hki.trans hij) hkj
  · exact zero_le_one
  · exact le_rfl

/-- For $\ell \ge 1$, the geometric sum $\sum_{t = 0}^{\ell - 1} X^t$ equals
`symmInterval R (ℓ - 1) 0`. -/
theorem sum_range_X_pow_eq_symmInterval (R : Type*) [Semiring R] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∑ t ∈ Finset.range ℓ, (X : R[X]) ^ t) = symmInterval R (ℓ - 1) 0 := by
  rw [symmInterval_def, Nat.sub_zero]
  congr 1
  ext t
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

/-- For $\ell \ge 1$, the geometric polynomial $\sum_{t = 0}^{\ell - 1} X^t \in R[X]$ is
palindromic at formal degree $\ell - 1$. -/
theorem isPalindromicAt_sum_range_X_pow (R : Type*) [Semiring R] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsPalindromicAt (ℓ - 1) (∑ t ∈ Finset.range ℓ, (X : R[X]) ^ t) := by
  rw [sum_range_X_pow_eq_symmInterval R hℓ]
  exact isPalindromicAt_symmInterval R (ℓ - 1) 0

/-- For $\ell \ge 1$, the geometric polynomial $\sum_{t = 0}^{\ell - 1} X^t \in R[X]$ over a
preordered semiring with $0 \le 1$ is unimodal at degree bound $\ell - 1$. -/
theorem isUnimodalAt_sum_range_X_pow (R : Type*) [Semiring R] [Preorder R] [ZeroLEOneClass R]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∑ t ∈ Finset.range ℓ, (X : R[X]) ^ t).IsUnimodalAt (ℓ - 1) := by
  rw [sum_range_X_pow_eq_symmInterval R hℓ]
  exact isUnimodalAt_symmInterval R (ℓ - 1) 0

/-- Over any preordered semiring, the geometric polynomial $\sum_{t = 0}^{\ell - 1} X^t \in R[X]$
is intrinsically unimodal for every $\ell \in \mathbb{N}$. -/
theorem isUnimodal_sum_range_X_pow (R : Type*) [Semiring R] [Preorder R] (ℓ : ℕ) :
    (∑ t ∈ Finset.range ℓ, (X : R[X]) ^ t).IsUnimodal := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp only [Finset.range_zero, Finset.sum_empty, isUnimodal_def, natDegree_zero,
      isUnimodalAt_def, coeff_zero]
    exact IsUnimodalFin.const 0 0
  · by_cases hR : Nontrivial R
    · have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
      set p : R[X] := ∑ t ∈ Finset.range ℓ, X ^ t
      have hp_coeff : ∀ i, p.coeff i = if i < ℓ then 1 else 0 := fun i ↦ by
        dsimp only [p]
        rw [sum_range_X_pow_eq_symmInterval R hℓ, coeff_symmInterval]
        have hiff : (0 ≤ i ∧ i ≤ ℓ - 1 - 0) ↔ i < ℓ := by omega
        simp only [hiff]
      have hp_deg : p.natDegree = ℓ - 1 := by
        apply le_antisymm
        · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
          rw [hp_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        · refine le_natDegree_of_ne_zero ?_
          rw [hp_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
          exact one_ne_zero
      rw [isUnimodal_def, hp_deg, isUnimodalAt_def]
      have hconst : (fun i : Fin (ℓ - 1 + 1) ↦ p.coeff i.val) = fun _ ↦ (1 : R) := by
        ext i
        rw [hp_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      rw [hconst]
      exact IsUnimodalFin.const (ℓ - 1) 1
    · have := not_nontrivial_iff_subsingleton.mp hR
      rw [isUnimodal_def, isUnimodalAt_def]
      exact IsUnimodalFin.of_monotone fun _ _ _ ↦ le_of_eq (Subsingleton.elim _ _)

end GeometricPolynomials

section AndrewsTheorem

private lemma coeff_mul_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ j, 0 ≤ q.coeff j) (k : ℕ) :
    0 ≤ (p * q).coeff k := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun uv _ ↦ mul_nonneg (hp uv.1) (hq uv.2)

/-- **Andrews' Product Theorem (bounded-degree form)**: over a partially ordered ring, if
$p, q \in R[X]$ have nonnegative coefficients, are palindromic at $d$ and $e$, and are unimodal
at $d$ and $e$, then $p q$ is unimodal at $d + e$. -/
theorem IsUnimodalAt.mul_of_isPalindromicAt {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] {d e : ℕ} {p q : R[X]}
    (hp₀ : ∀ i, 0 ≤ p.coeff i) (hq₀ : ∀ j, 0 ≤ q.coeff j)
    (hp_pal : IsPalindromicAt d p) (hq_pal : IsPalindromicAt e q)
    (hp_uni : p.IsUnimodalAt d) (hq_uni : q.IsUnimodalAt e) :
    (p * q).IsUnimodalAt (d + e) := by
  have hpL : IsLefschetzAt d p := isLefschetzAt_iff_isUnimodalAt.mpr ⟨hp_pal, hp₀, hp_uni⟩
  have hqL : IsLefschetzAt e q := isLefschetzAt_iff_isUnimodalAt.mpr ⟨hq_pal, hq₀, hq_uni⟩
  exact (isLefschetzAt_iff_isUnimodalAt.mp (hpL.mul hqL)).2.2

/-- **Andrews' Product Theorem (intrinsic unimodality form)**: over a partially ordered ring, if
$p, q \in R[X]$ have nonnegative coefficients and are palindromic and unimodal at $d$ and $e$,
then $p q$ is intrinsically unimodal. -/
theorem IsUnimodal.mul_of_isPalindromicAt {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] {d e : ℕ} {p q : R[X]}
    (hp₀ : ∀ i, 0 ≤ p.coeff i) (hq₀ : ∀ j, 0 ≤ q.coeff j)
    (hp_pal : IsPalindromicAt d p) (hq_pal : IsPalindromicAt e q)
    (hp_uni : p.IsUnimodalAt d) (hq_uni : q.IsUnimodalAt e) :
    (p * q).IsUnimodal :=
  (isUnimodalAt_iff_isUnimodal_of_natDegree_le (coeff_mul_nonneg hp₀ hq₀)
    (hp_pal.mul hq_pal).natDegree_le).mp
    (IsUnimodalAt.mul_of_isPalindromicAt hp₀ hq₀ hp_pal hq_pal hp_uni hq_uni)

/-- **Andrews' Product Theorem**: over any partially ordered ring $R$ (in particular $\mathbb{Z}$,
$\mathbb{R}$, or any linearly ordered ring), if $p, q \in R[X]$ have nonnegative coefficients, are
palindromic at $d$ and $e$, and are unimodal at $d$ and $e$, then $p q$ has nonnegative
coefficients, is palindromic at $d + e$, is unimodal at $d + e$, and is unimodal. -/
theorem andrews_unimodal_mul {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    {d e : ℕ} {p q : R[X]}
    (hp₀ : ∀ i, 0 ≤ p.coeff i) (hq₀ : ∀ j, 0 ≤ q.coeff j)
    (hp_pal : IsPalindromicAt d p) (hq_pal : IsPalindromicAt e q)
    (hp_uni : p.IsUnimodalAt d) (hq_uni : q.IsUnimodalAt e) :
    (∀ k, 0 ≤ (p * q).coeff k) ∧
      IsPalindromicAt (d + e) (p * q) ∧
      (p * q).IsUnimodalAt (d + e) ∧
      (p * q).IsUnimodal :=
  ⟨coeff_mul_nonneg hp₀ hq₀,
    hp_pal.mul hq_pal,
    IsUnimodalAt.mul_of_isPalindromicAt hp₀ hq₀ hp_pal hq_pal hp_uni hq_uni,
    IsUnimodal.mul_of_isPalindromicAt hp₀ hq₀ hp_pal hq_pal hp_uni hq_uni⟩

/-- Finite-product form of **Andrews' Product Theorem**: over a partially ordered commutative
ring, a finite product $\prod_{x \in s} f_x$ of coefficientwise nonnegative polynomials
palindromic and unimodal at $D_x$ has nonnegative coefficients, is palindromic and unimodal at
$\sum_{x \in s} D_x$, and is unimodal. -/
theorem andrews_unimodal_prod {R ι : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (s : Finset ι) (D : ι → ℕ) (f : ι → R[X])
    (h₀ : ∀ x ∈ s, ∀ k, 0 ≤ (f x).coeff k)
    (hpal : ∀ x ∈ s, IsPalindromicAt (D x) (f x))
    (huni : ∀ x ∈ s, (f x).IsUnimodalAt (D x)) :
    (∀ k, 0 ≤ (∏ x ∈ s, f x).coeff k) ∧
      IsPalindromicAt (∑ x ∈ s, D x) (∏ x ∈ s, f x) ∧
      (∏ x ∈ s, f x).IsUnimodalAt (∑ x ∈ s, D x) ∧
      (∏ x ∈ s, f x).IsUnimodal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have h1 := PaperLib.Polynomial.IsLefschetzAt.one_zero (R := R)
    obtain ⟨h1_pal, h1_nonneg, h1_uni0⟩ := isLefschetzAt_iff_isUnimodalAt.mp h1
    exact ⟨h1_nonneg, h1_pal, h1_uni0,
      (isUnimodalAt_iff_isUnimodal_of_natDegree_le h1_nonneg natDegree_one.le).mp h1_uni0⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    obtain ⟨hs₀, hs_pal, hs_uni, _⟩ := ih
      (fun x hx ↦ h₀ x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hpal x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ huni x (Finset.mem_insert_of_mem hx))
    exact andrews_unimodal_mul
      (h₀ a (Finset.mem_insert_self a s)) hs₀
      (hpal a (Finset.mem_insert_self a s)) hs_pal
      (huni a (Finset.mem_insert_self a s)) hs_uni

end AndrewsTheorem

section Benchmarks

private lemma one_add_X_add_X_sq_eq_sum_range :
    (1 + X + X ^ 2 : ℝ[X]) = ∑ t ∈ Finset.range 3, (X : ℝ[X]) ^ t := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    zero_add]

/-- Concrete positive witness: $1 + X + X^2 \in \mathbb{R}[X]$ is palindromic at formal degree
$2$. -/
theorem isPalindromicAt_one_add_X_add_X_sq :
    IsPalindromicAt 2 (1 + X + X ^ 2 : ℝ[X]) := by
  rw [one_add_X_add_X_sq_eq_sum_range]
  exact isPalindromicAt_sum_range_X_pow ℝ (ℓ := 3) (by decide)

/-- Concrete positive witness: $1 + X + X^2 \in \mathbb{R}[X]$ is unimodal at degree bound $2$. -/
theorem isUnimodalAt_one_add_X_add_X_sq :
    (1 + X + X ^ 2 : ℝ[X]).IsUnimodalAt 2 := by
  rw [one_add_X_add_X_sq_eq_sum_range]
  exact isUnimodalAt_sum_range_X_pow ℝ (ℓ := 3) (by decide)

/-- Concrete positive witness: $1 + X + X^2 \in \mathbb{R}[X]$ is intrinsically unimodal. -/
theorem isUnimodal_one_add_X_add_X_sq :
    (1 + X + X ^ 2 : ℝ[X]).IsUnimodal := by
  rw [one_add_X_add_X_sq_eq_sum_range]
  exact isUnimodal_sum_range_X_pow ℝ 3

/-- Concrete negative witness: $1 + 2 X^2 \in \mathbb{R}[X]$ has coefficient valley $(1, 0, 2)$ and
is not unimodal. -/
theorem not_isUnimodal_one_add_two_mul_X_sq :
    ¬ (1 + 2 * X ^ 2 : ℝ[X]).IsUnimodal := by
  set p : ℝ[X] := 1 + 2 * X ^ 2
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 0 := by simp [p, coeff_one]
  have hc2 : p.coeff 2 = 2 := by simp [p, coeff_one]
  have hdeg : p.natDegree = 2 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      simp [p, coeff_one, coeff_X_pow, show n ≠ 0 by omega, show n ≠ 2 by omega]
    · exact le_natDegree_of_ne_zero (by rw [hc2]; norm_num)
  rw [isUnimodal_def, hdeg, isUnimodalAt_iff_exists_le]
  rintro ⟨t, htd, hmono, hanti⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · have h21 := hanti 1 2 (by omega) (by omega) (by omega)
    linarith
  · have h01 := hmono 0 1 (by omega) (by omega)
    linarith

/-- Sharpness witness for `isUnimodalAt_iff_isUnimodal_of_natDegree_le`: $-X \in \mathbb{Z}[X]$ has
$\mathrm{natDegree}(-X) = 1 \le 2$ and is unimodal, yet is not unimodal at degree bound $2$ when
the nonnegativity hypothesis $0 \le p_i$ is omitted. -/
theorem isUnimodal_neg_X_and_not_isUnimodalAt_two :
    (-X : ℤ[X]).natDegree ≤ 2 ∧ (-X : ℤ[X]).IsUnimodal ∧ ¬ (-X : ℤ[X]).IsUnimodalAt 2 := by
  have hdeg : (-X : ℤ[X]).natDegree = 1 := by simp
  refine ⟨by omega, ?_, ?_⟩
  · rw [isUnimodal_def, hdeg, isUnimodalAt_iff_exists_le]
    refine ⟨0, by omega, fun i j hij hj0 ↦ ?_, fun i j _ hij hj1 ↦ ?_⟩
    · obtain rfl : j = 0 := by omega
      obtain rfl : i = 0 := by omega
      exact le_rfl
    · interval_cases j <;> interval_cases i <;> simp [coeff_X]
  · rw [isUnimodalAt_iff_exists_le]
    rintro ⟨t, htd, hmono, hanti⟩
    rcases le_or_gt t 1 with ht1 | ht2
    · have h := hanti 1 2 ht1 (by omega) (by omega)
      simp [coeff_X] at h
    · have h := hmono 0 1 (by omega) (by omega)
      simp [coeff_X] at h

/-- Positive unimodal benchmark without palindromicity:
$1 + X + X^2 + 5 X^3 \in \mathbb{Z}[X]$ has monotone coefficients $(1, 1, 1, 5)$ and is
unimodal. -/
theorem isUnimodal_one_add_X_add_X_sq_add_five_X_cube :
    (1 + X + X ^ 2 + 5 * X ^ 3 : ℤ[X]).IsUnimodal := by
  set h : ℤ[X] := 1 + X + X ^ 2 + 5 * X ^ 3
  have hc0 : h.coeff 0 = 1 := by simp [h, coeff_X]
  have hc1 : h.coeff 1 = 1 := by simp [h, coeff_one, coeff_X]
  have hc2 : h.coeff 2 = 1 := by simp [h, coeff_one, coeff_X]
  have hc3 : h.coeff 3 = 5 := by simp [h, coeff_one, coeff_X]
  have hdeg : h.natDegree = 3 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      simp [h, coeff_one, coeff_X, coeff_X_pow, show n ≠ 0 by omega, show 1 ≠ n by omega,
        show n ≠ 2 by omega, show n ≠ 3 by omega]
    · exact le_natDegree_of_ne_zero (by rw [hc3]; decide)
  rw [isUnimodal_def, hdeg, isUnimodalAt_iff_exists_le]
  refine ⟨3, le_rfl, fun i j hij hjt ↦ ?_, fun i j hti hij hjd ↦ ?_⟩
  · interval_cases j <;> interval_cases i <;> simp [hc0, hc1, hc2, hc3]
  · obtain rfl : i = 3 := by omega
    obtain rfl : j = 3 := by omega
    exact le_rfl

/-- Sharpness benchmark for Andrews' theorem: although $1 + X + X^2 + 5 X^3 \in \mathbb{Z}[X]$ is
nonnegative and unimodal, its square $(1 + X + X^2 + 5 X^3)^2$ has coefficients
$(1, 2, 3, 12, 11, 10, 25)$ and is not unimodal. -/
theorem not_isUnimodal_one_add_X_add_X_sq_add_five_X_cube_sq :
    ¬ ((1 + X + X ^ 2 + 5 * X ^ 3 : ℤ[X]) ^ 2).IsUnimodal := by
  set Q : ℤ[X] := (1 + X + X ^ 2 + 5 * X ^ 3) ^ 2
  have hQ_eq : Q = 1 + 2 * X + 3 * X ^ 2 + 12 * X ^ 3 + 11 * X ^ 4 + 10 * X ^ 5 + 25 * X ^ 6 := by
    dsimp [Q]
    ring
  have hc3 : Q.coeff 3 = 12 := by rw [hQ_eq]; simp [coeff_one, coeff_X]
  have hc4 : Q.coeff 4 = 11 := by rw [hQ_eq]; simp [coeff_one, coeff_X]
  have hc6 : Q.coeff 6 = 25 := by rw [hQ_eq]; simp [coeff_one, coeff_X]
  have hdeg : Q.natDegree = 6 := by
    apply le_antisymm
    · rw [hQ_eq]
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      simp [coeff_one, coeff_X, coeff_X_pow, show n ≠ 0 by omega, show 1 ≠ n by omega,
        show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
        show n ≠ 6 by omega]
    · exact le_natDegree_of_ne_zero (by rw [hc6]; decide)
  rw [isUnimodal_def, hdeg, isUnimodalAt_iff_exists_le]
  rintro ⟨t, htd, hmono, hanti⟩
  rcases le_or_gt t 4 with ht4 | ht5
  · have h46 := hanti 4 6 ht4 (by omega) (by omega)
    omega
  · have h34 := hmono 3 4 (by omega) (by omega)
    omega

/-- Existential sharpness witness for the palindromicity hypothesis in Andrews' theorem: there
exists $p \in \mathbb{Z}[X]$ with nonnegative coefficients such that $p$ is unimodal while $p^2$ is
not unimodal. -/
theorem exists_isUnimodal_nonneg_not_isUnimodal_sq :
    ∃ p : ℤ[X], (∀ i, 0 ≤ p.coeff i) ∧ p.IsUnimodal ∧ ¬ (p ^ 2).IsUnimodal := by
  refine ⟨1 + X + X ^ 2 + 5 * X ^ 3, fun i ↦ ?_,
    isUnimodal_one_add_X_add_X_sq_add_five_X_cube,
    not_isUnimodal_one_add_X_add_X_sq_add_five_X_cube_sq⟩
  rcases lt_or_ge i 4 with hi | hi
  · interval_cases i <;> simp [coeff_one, coeff_X]
  · simp [coeff_one, coeff_X, coeff_X_pow, show i ≠ 0 by omega, show 1 ≠ i by omega,
      show i ≠ 2 by omega, show i ≠ 3 by omega]

end Benchmarks

end Polynomial
