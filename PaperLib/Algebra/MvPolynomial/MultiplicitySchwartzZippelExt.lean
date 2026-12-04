module

public import PaperLib.Algebra.MvPolynomial.HasseDeriv
public import PaperLib.Algebra.MvPolynomial.Taylor
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.MvPolynomial.DirectionalOrder

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Finset
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Grid

/-!
# Univariate Vanishing Order, Affine Line Restrictions, and Multiplicity Schwartz–Zippel

This module builds characteristic-free multiplicity and line-restriction infrastructure on top of
`PaperLib.Algebra.MvPolynomial.HasseDeriv`, `PaperLib.Algebra.MvPolynomial.Taylor`,
`TauCeti.RingTheory.MvPolynomial.DirectionalOrder`, and
`TauCeti.RingTheory.MvPolynomial.HasseDeriv.Grid`:

1. **Univariate polynomial vanishing order (`Polynomial.vanishingOrder`)**: over any semiring `R`,
   the vanishing order `P.vanishingOrder a : ℕ∞` at `a : R` is the formal power series order of the
   Taylor translate `Polynomial.taylor a P`. It is characterized unconditionally by Hasse
   derivatives (`Polynomial.le_vanishingOrder_iff`, `Polynomial.vanishingOrder_eq_coe_iff`),
   satisfies `Polynomial.vanishingOrder_taylor` and affine-reparametrization invariance
   `Polynomial.vanishingOrder_comp_C_add_C_mul_X`, agrees with `Polynomial.rootMultiplicity` for
   nonzero polynomials over any commutative ring
   (`Polynomial.vanishingOrder_eq_rootMultiplicity_of_ne_zero`), and sums over any finite set to
   at most `P.natDegree` over integral domains (`Polynomial.sum_vanishingOrder_le_natDegree`).
2. **Hasse-derivative order characterizations and affine line restrictions
   (`MvPolynomial.le_orderAt_iff_forall_hasseDeriv`, `MvPolynomial.lineRestrict`,
   `MvPolynomial.lineOrder`)**: characterizes `MvPolynomial.orderAt` in terms of
   `MvPolynomial.hasseDeriv` over any commutative semiring, proves the Hasse-derivative order drop
   bound `MvPolynomial.le_orderAt_hasseDeriv_of_le`, defines `P.lineRestrict a b` and its vanishing
   order `P.lineOrder a b t₀`, proves `P.orderAt (a + t₀ • b) ≤ P.lineOrder a b t₀`, and
   establishes parametrization invariance `MvPolynomial.lineOrder_eq_of_lineRange_eq` over every
   field (including `ZMod 2`).
3. **Generalized Schwartz–Zippel lemma with multiplicities (Dvir–Kopparty–Saraf–Sudan)**: over any
   integral domain `R` and finite grid `S ^ σ`, every nonzero multivariate polynomial `P` satisfies
   `∑ p ∈ Fintype.piFinset (fun _ : σ ↦ S), P.orderAt p ≤`
   `(P.totalDegree * S.card ^ (Fintype.card σ - 1) : ℕ∞)` (`MvPolynomial.sum_orderAt_piFinset_le`,
   `MvPolynomial.sum_orderAt_le`), yielding the natural-number multiplicity sum and
   uniform-multiplicity bounds `MvPolynomial.sum_le_totalDegree_mul_card_pow_of_le_orderAt` and
   `MvPolynomial.card_mul_le_totalDegree_mul_card_pow_of_le_orderAt`.
4. **Concrete witnesses**: sharpness of multiplicity Schwartz–Zippel on `(X 0 - X 1) ^ 2` over
   `ZMod 3`, characteristic-`2` separation of `orderAt` from iterated `pderiv` on `X 0 ^ 2` over
   `ZMod 2`, and strict vs. exact line-order behavior with two-point line invariance on `X 0 * X 1`
   over `ZMod 2`.

## Main declarations

* `Polynomial.vanishingOrder`, `Polynomial.vanishingOrder_def`, `Polynomial.vanishingOrder_zero`,
  `Polynomial.vanishingOrder_eq_top_iff`, `Polynomial.le_vanishingOrder_iff`,
  `Polynomial.vanishingOrder_eq_coe_iff`, `Polynomial.vanishingOrder_taylor`,
  `Polynomial.vanishingOrder_eq_rootMultiplicity_of_ne_zero`,
  `Polynomial.sum_vanishingOrder_le_natDegree`,
  `Polynomial.vanishingOrder_comp_C_add_C_mul_X_of_isUnit`,
  `Polynomial.vanishingOrder_comp_C_add_C_mul_X`: univariate vanishing order via Taylor shifts,
  Hasse-derivative characterization, domain root-multiplicity identification, degree bound, and
  affine invariance.
* `MvPolynomial.le_orderAt_iff_forall_hasseDeriv`, `MvPolynomial.orderAt_eq_coe_iff_hasseDeriv`,
  `MvPolynomial.le_orderAt_hasseDeriv_of_le`: characteristic-free Hasse-derivative characterizations
  and shift bounds for `MvPolynomial.orderAt`.
* `MvPolynomial.lineRestrict`, `MvPolynomial.lineRestrict_def`, `MvPolynomial.lineRestrict_C`,
  `MvPolynomial.lineRestrict_X`, `MvPolynomial.eval_lineRestrict`,
  `MvPolynomial.coeff_lineRestrict`, `MvPolynomial.natDegree_lineRestrict_le`,
  `MvPolynomial.lineOrder`, `MvPolynomial.lineOrder_def`, `MvPolynomial.lineOrder_zero`,
  `MvPolynomial.lineOrder_eq_top_iff`, `MvPolynomial.le_lineOrder_iff`,
  `MvPolynomial.orderAt_le_lineOrder`, `MvPolynomial.lineOrder_eq_of_lineRange_eq`: affine line
  restrictions, line vanishing orders, ambient-order comparison, and field reparametrization
  invariance.
* `MvPolynomial.sum_orderAt_piFinset_le`, `MvPolynomial.sum_orderAt_le`,
  `MvPolynomial.sum_le_totalDegree_mul_card_pow_of_le_orderAt`,
  `MvPolynomial.card_mul_le_totalDegree_mul_card_pow_of_le_orderAt`: generalized Schwartz–Zippel
  lemma with multiplicities over arbitrary integral domains and finite index sets.
* `MvPolynomial.sum_orderAt_X_zero_sub_X_one_sq_zmod_three`,
  `MvPolynomial.char_two_orderAt_vs_pderiv_X_sq`,
  `MvPolynomial.lineOrder_X_zero_mul_X_one_zmod_two`: concrete sharpness, characteristic-`2`
  separation, and line-order witnesses.
-/

@[expose] public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The order of vanishing of a univariate polynomial `P` at `a : R`, defined as the formal power
series order of its Taylor translate `Polynomial.taylor a P`. Equals `⊤` iff `P = 0`. -/
noncomputable def vanishingOrder (P : R[X]) (a : R) : ℕ∞ :=
  (taylor a P : PowerSeries R).order

/-- Definitional formula for `Polynomial.vanishingOrder`. -/
theorem vanishingOrder_def (P : R[X]) (a : R) :
    P.vanishingOrder a = (taylor a P : PowerSeries R).order :=
  rfl

/-- The zero polynomial has infinite vanishing order at every point. -/
@[simp, grind =]
theorem vanishingOrder_zero (a : R) : (0 : R[X]).vanishingOrder a = ⊤ := by
  simp [vanishingOrder_def]

/-- A univariate polynomial has infinite vanishing order at `a` iff it is the zero polynomial. -/
@[simp]
theorem vanishingOrder_eq_top_iff {P : R[X]} {a : R} :
    P.vanishingOrder a = ⊤ ↔ P = 0 := by
  rw [vanishingOrder_def, PowerSeries.order_eq_top, Polynomial.coe_eq_zero_iff, taylor_eq_zero]

/-- **Hasse-derivative characterization of vanishing order**: `(n : ℕ∞) ≤ P.vanishingOrder a` iff
all Hasse derivatives `(Polynomial.hasseDeriv k P).eval a` with `k < n` vanish. -/
theorem le_vanishingOrder_iff {P : R[X]} {a : R} {n : ℕ} :
    (n : ℕ∞) ≤ P.vanishingOrder a ↔ ∀ k < n, (hasseDeriv k P).eval a = 0 := by
  rw [vanishingOrder_def, PowerSeries.nat_le_order_iff]
  simp [Polynomial.coeff_coe, taylor_coeff]

/-- Extended-natural characterization of `Polynomial.vanishingOrder`. -/
theorem enat_le_vanishingOrder_iff {P : R[X]} {a : R} {n : ℕ∞} :
    n ≤ P.vanishingOrder a ↔ ∀ k : ℕ, (k : ℕ∞) < n → (hasseDeriv k P).eval a = 0 := by
  rw [vanishingOrder_def, PowerSeries.le_order_iff]
  simp [Polynomial.coeff_coe, taylor_coeff]

/-- Exact finite vanishing order via Hasse derivatives: `P.vanishingOrder a = n` iff the `n`-th
Hasse derivative does not vanish at `a` and all lower Hasse derivatives vanish at `a`. -/
theorem vanishingOrder_eq_coe_iff {P : R[X]} {a : R} {n : ℕ} :
    P.vanishingOrder a = n ↔
      (hasseDeriv n P).eval a ≠ 0 ∧ ∀ k < n, (hasseDeriv k P).eval a = 0 := by
  rw [vanishingOrder_def, PowerSeries.order_eq_nat]
  simp [Polynomial.coeff_coe, taylor_coeff]

/-- If `(hasseDeriv k P).eval a ≠ 0`, then `P.vanishingOrder a ≤ k`. -/
theorem vanishingOrder_le_of_eval_hasseDeriv_ne_zero {P : R[X]} {a : R} {k : ℕ}
    (hk : (hasseDeriv k P).eval a ≠ 0) : P.vanishingOrder a ≤ k := by
  rw [vanishingOrder_def]
  exact PowerSeries.order_le k (by simpa [Polynomial.coeff_coe, taylor_coeff] using hk)

/-- `P.vanishingOrder a = 0` iff `P.eval a ≠ 0`. -/
theorem vanishingOrder_eq_zero_iff {P : R[X]} {a : R} :
    P.vanishingOrder a = 0 ↔ P.eval a ≠ 0 := by
  rw [← not_iff_not, not_not, ← Ne, vanishingOrder_def,
    PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, taylor_coeff_zero]

/-- `0 < P.vanishingOrder a` iff `P.eval a = 0`. -/
theorem vanishingOrder_pos_iff {P : R[X]} {a : R} :
    0 < P.vanishingOrder a ↔ P.eval a = 0 := by
  rw [pos_iff_ne_zero, Ne, vanishingOrder_eq_zero_iff, not_not]

/-- A nonzero constant polynomial has vanishing order `0` at every point. -/
theorem vanishingOrder_C_of_ne_zero {r : R} (hr : r ≠ 0) (a : R) :
    (C r).vanishingOrder a = 0 :=
  vanishingOrder_eq_zero_iff.mpr (by simpa using hr)

/-- Over a nontrivial semiring, `1` has vanishing order `0` at every point. -/
@[simp]
theorem vanishingOrder_one [Nontrivial R] (a : R) : (1 : R[X]).vanishingOrder a = 0 := by
  simpa using vanishingOrder_C_of_ne_zero (one_ne_zero (α := R)) a

/-- A constant polynomial has the same vanishing order at every pair of points. -/
theorem vanishingOrder_C_eq_vanishingOrder_C (r a b : R) :
    (C r).vanishingOrder a = (C r).vanishingOrder b := by
  simp [vanishingOrder_def]

/-- The vanishing order of `P` at `a` agrees with the trailing degree of `Polynomial.taylor a P`. -/
theorem vanishingOrder_eq_trailingDegree_taylor (P : R[X]) (a : R) :
    P.vanishingOrder a = (taylor a P).trailingDegree := by
  by_cases hP : P = 0
  · subst hP
    simp [vanishingOrder_def]
  have hQ : taylor a P ≠ 0 := (taylor_eq_zero a P).not.mpr hP
  have hS : (taylor a P : PowerSeries R) ≠ 0 := Polynomial.coe_eq_zero_iff.not.mpr hQ
  set m : ℕ := (taylor a P : PowerSeries R).order.toNat
  have hm : (taylor a P : PowerSeries R).order = m :=
    (PowerSeries.coe_toNat_order hS).symm
  have hm_ne : (taylor a P).coeff m ≠ 0 := by
    simpa [Polynomial.coeff_coe] using PowerSeries.coeff_order hS
  have hm_lt : ∀ k < m, (taylor a P).coeff k = 0 := fun k hk ↦ by
    simpa [Polynomial.coeff_coe] using PowerSeries.coeff_of_lt_order_toNat k hk
  have hle : (taylor a P).trailingDegree ≤ m := trailingDegree_le_of_ne_zero hm_ne
  have hge : (m : ℕ∞) ≤ (taylor a P).trailingDegree := by
    rw [Polynomial.trailingDegree]
    refine Finset.le_min fun k hk ↦ ?_
    by_contra hlt
    have hlt' : k < m := Nat.cast_lt.mp (not_le.mp hlt)
    exact (mem_support_iff.mp hk) (hm_lt k hlt')
  rw [vanishingOrder_def, hm]
  exact le_antisymm hge hle

/-- Over any semiring, the vanishing order of a nonzero polynomial `P` at a point is at most
`P.natDegree`. -/
theorem vanishingOrder_le_natDegree_of_ne_zero {P : R[X]} (hP : P ≠ 0) (a : R) :
    P.vanishingOrder a ≤ (P.natDegree : ℕ∞) := by
  refine vanishingOrder_le_of_eval_hasseDeriv_ne_zero ?_
  rw [← taylor_coeff, coeff_taylor_natDegree]
  exact leadingCoeff_ne_zero.mpr hP

/-- The vanishing order of a sum is at least the minimum of the vanishing orders of the summands. -/
theorem min_vanishingOrder_le_vanishingOrder_add (P Q : R[X]) (a : R) :
    min (P.vanishingOrder a) (Q.vanishingOrder a) ≤ (P + Q).vanishingOrder a := by
  simpa only [vanishingOrder_def, map_add, Polynomial.coe_add] using
    PowerSeries.min_order_le_order_add
      (taylor a P : PowerSeries R) (taylor a Q : PowerSeries R)

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The vanishing order of the Taylor shift `taylor a P` at `b` equals
`P.vanishingOrder (b + a)`. -/
@[simp]
theorem vanishingOrder_taylor (a b : R) (P : R[X]) :
    (taylor a P).vanishingOrder b = P.vanishingOrder (b + a) := by
  rw [vanishingOrder_def, vanishingOrder_def, taylor_taylor]

/-- The vanishing order of a product is at least the sum of the vanishing orders. -/
theorem le_vanishingOrder_mul (P Q : R[X]) (a : R) :
    P.vanishingOrder a + Q.vanishingOrder a ≤ (P * Q).vanishingOrder a := by
  simpa only [vanishingOrder_def, taylor_mul, Polynomial.coe_mul] using
    PowerSeries.le_order_mul (taylor a P : PowerSeries R) (taylor a Q : PowerSeries R)

/-- Over a commutative semiring without zero divisors, `vanishingOrder` is additive on products. -/
theorem vanishingOrder_mul [NoZeroDivisors R] (P Q : R[X]) (a : R) :
    (P * Q).vanishingOrder a = P.vanishingOrder a + Q.vanishingOrder a := by
  simpa only [vanishingOrder_def, taylor_mul, Polynomial.coe_mul] using
    PowerSeries.order_mul (taylor a P : PowerSeries R) (taylor a Q : PowerSeries R)

/-- Over a nontrivial commutative semiring without zero divisors, `(P ^ k).vanishingOrder a` equals
`k • P.vanishingOrder a`. -/
theorem vanishingOrder_pow [NoZeroDivisors R] [Nontrivial R] (P : R[X]) (a : R) (k : ℕ) :
    (P ^ k).vanishingOrder a = k • P.vanishingOrder a := by
  simpa only [vanishingOrder_def, taylor_pow, Polynomial.coe_pow] using
    PowerSeries.order_pow (taylor a P : PowerSeries R) k

private lemma coeff_comp_C_mul_X (F : R[X]) (c : R) (k : ℕ) :
    (F.comp (C c * X)).coeff k = F.coeff k * c ^ k := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n r =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      C_mul_X_pow_eq_monomial, coeff_monomial_apply, coeff_monomial_apply]
    split_ifs with h
    · subst h; ring
    · simp

private lemma coeff_taylor_comp_C_add_C_mul_X (P : R[X]) (b c t : R) (k : ℕ) :
    (taylor t (P.comp (C b + C c * X))).coeff k =
      (taylor (b + c * t) P).coeff k * c ^ k := by
  have hcomp :
      taylor t (P.comp (C b + C c * X)) = (taylor (b + c * t) P).comp (C c * X) := by
    rw [taylor_apply, taylor_apply, comp_assoc, comp_assoc]
    congr 1
    simp only [add_comp, C_comp, mul_comp, X_comp, mul_add, C_add, C_mul]
    ring
  rw [hcomp, coeff_comp_C_mul_X]

/-- Affine invariance of univariate vanishing order under unit scaling: if `IsUnit c`, then
`(P.comp (C b + C c * X)).vanishingOrder t = P.vanishingOrder (b + c * t)`. -/
theorem vanishingOrder_comp_C_add_C_mul_X_of_isUnit (P : R[X]) (b : R) {c : R}
    (hc : IsUnit c) (t : R) :
    (P.comp (C b + C c * X)).vanishingOrder t = P.vanishingOrder (b + c * t) := by
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
  rw [vanishingOrder_def, vanishingOrder_def, PowerSeries.nat_le_order_iff,
    PowerSeries.nat_le_order_iff]
  refine forall₂_congr fun k _ ↦ ?_
  simp only [Polynomial.coeff_coe, coeff_taylor_comp_C_add_C_mul_X]
  exact (hc.pow k).mul_left_eq_zero

/-- Affine invariance of univariate vanishing order over a zero-divisor-free commutative semiring:
if `c ≠ 0`, then `(P.comp (C b + C c * X)).vanishingOrder t = P.vanishingOrder (b + c * t)`. -/
theorem vanishingOrder_comp_C_add_C_mul_X [NoZeroDivisors R] (P : R[X]) (b : R) {c : R}
    (hc : c ≠ 0) (t : R) :
    (P.comp (C b + C c * X)).vanishingOrder t = P.vanishingOrder (b + c * t) := by
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
  rw [vanishingOrder_def, vanishingOrder_def, PowerSeries.nat_le_order_iff,
    PowerSeries.nat_le_order_iff]
  refine forall₂_congr fun k _ ↦ ?_
  simp only [Polynomial.coeff_coe, coeff_taylor_comp_C_add_C_mul_X]
  exact mul_eq_zero_iff_right (pow_ne_zero k hc)

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Negating a polynomial preserves its vanishing order. -/
@[simp]
theorem vanishingOrder_neg (P : R[X]) (a : R) : (-P).vanishingOrder a = P.vanishingOrder a := by
  simpa only [vanishingOrder_def, map_neg, Polynomial.coe_neg] using
    PowerSeries.order_neg (taylor a P : PowerSeries R)

/-- Over a nontrivial commutative ring, `X - C a` has vanishing order `1` at `a`. -/
theorem vanishingOrder_X_sub_C [Nontrivial R] (a : R) : (X - C a).vanishingOrder a = 1 := by
  rw [← Nat.cast_one, vanishingOrder_eq_coe_iff]
  refine ⟨by simp, fun k hk ↦ ?_⟩
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  subst hk0
  simp

/-- Over any commutative ring, the vanishing order of any nonzero polynomial `P` at `a` equals
its root multiplicity `P.rootMultiplicity a`. -/
theorem vanishingOrder_eq_rootMultiplicity_of_ne_zero {P : R[X]} (hP : P ≠ 0) (a : R) :
    P.vanishingOrder a = P.rootMultiplicity a := by
  rw [vanishingOrder_def, PowerSeries.order_eq_nat]
  simp_rw [Polynomial.coeff_coe, taylor_coeff]
  exact ⟨eval_hasseDeriv_rootMultiplicity_ne_zero hP a,
    (le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hP).1 le_rfl⟩

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain, for every nonzero univariate polynomial `P` and finite set
`S : Finset R`, the sum of vanishing orders `∑ a ∈ S, P.vanishingOrder a` is at most
`(P.natDegree : ℕ∞)`. -/
theorem sum_vanishingOrder_le_natDegree {P : R[X]} (hP : P ≠ 0) (S : Finset R) :
    ∑ a ∈ S, P.vanishingOrder a ≤ (P.natDegree : ℕ∞) := by
  calc ∑ a ∈ S, P.vanishingOrder a
      = ∑ a ∈ S, (P.rootMultiplicity a : ℕ∞) :=
        Finset.sum_congr rfl fun a _ ↦ vanishingOrder_eq_rootMultiplicity_of_ne_zero hP a
    _ = ((∑ a ∈ S, P.rootMultiplicity a : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (P.natDegree : ℕ∞) := Nat.cast_le.mpr (sum_rootMultiplicity_le_natDegree P S)

end Domain

end Polynomial

namespace MvPolynomial

open Finsupp

section OrderAtHasse

variable {σ R : Type*} [CommSemiring R]

/-- **Hasse-derivative characterization of multivariate vanishing order**: over any commutative
semiring, `(n : ℕ∞) ≤ P.orderAt a` iff `eval a (hasseDeriv d P) = 0` for all multi-indices `d`
with `d.degree < n`. -/
theorem le_orderAt_iff_forall_hasseDeriv {P : MvPolynomial σ R} {a : σ → R} {n : ℕ} :
    (n : ℕ∞) ≤ P.orderAt a ↔
      ∀ d : σ →₀ ℕ, d.degree < n → eval a (hasseDeriv d P) = 0 := by
  simp only [le_orderAt_iff_hasseJetAtHom, coeff_hasseJetAtHom]

/-- Extended-natural Hasse-derivative characterization of `MvPolynomial.orderAt`. -/
theorem enat_le_orderAt_iff_forall_hasseDeriv {P : MvPolynomial σ R} {a : σ → R} {n : ℕ∞} :
    n ≤ P.orderAt a ↔
      ∀ d : σ →₀ ℕ, (d.degree : ℕ∞) < n → eval a (hasseDeriv d P) = 0 := by
  simp only [le_orderAt_iff, coeff_taylor]

/-- **Exact finite vanishing order via Hasse derivatives**: `P.orderAt a = n` iff some Hasse
derivative of total order `n` is nonzero at `a` and every Hasse derivative of smaller total order
vanishes at `a`. -/
theorem orderAt_eq_coe_iff_hasseDeriv {P : MvPolynomial σ R} {a : σ → R} {n : ℕ} :
    P.orderAt a = n ↔
      (∃ d : σ →₀ ℕ, eval a (hasseDeriv d P) ≠ 0 ∧ d.degree = n) ∧
        ∀ d : σ →₀ ℕ, d.degree < n → eval a (hasseDeriv d P) = 0 := by
  simp only [orderAt_eq_coe_iff, coeff_taylor]

/-- Taking a Hasse derivative of order `d` lowers the vanishing order at `a` by at most
`d.degree`, in arbitrary characteristic. -/
theorem le_orderAt_hasseDeriv_of_le {P : MvPolynomial σ R} {a : σ → R} {n : ℕ}
    (hP : (n : ℕ∞) ≤ P.orderAt a) (d : σ →₀ ℕ) :
    ((n - d.degree : ℕ) : ℕ∞) ≤ (hasseDeriv d P).orderAt a := by
  rw [le_orderAt_iff_forall_hasseDeriv]
  intro α hα
  have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) α d) P
  rw [LinearMap.comp_apply, LinearMap.smul_apply, nsmul_eq_mul] at hcomp
  rw [hcomp, map_mul, map_natCast]
  have hdeg : (α + d).degree < n := by
    rw [map_add]
    omega
  rw [le_orderAt_iff_forall_hasseDeriv.mp hP (α + d) hdeg, mul_zero]

end OrderAtHasse

section LineRestrict

variable {σ R : Type*} [CommSemiring R]

/-- Restriction of a multivariate polynomial `P` to the affine line `t ↦ a + t • b` as a
univariate polynomial in `Polynomial R`. -/
noncomputable def lineRestrict (P : MvPolynomial σ R) (a b : σ → R) : Polynomial R :=
  aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) P

/-- Definitional formula for `MvPolynomial.lineRestrict`. -/
theorem lineRestrict_def (P : MvPolynomial σ R) (a b : σ → R) :
    P.lineRestrict a b =
      aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) P :=
  rfl

/-- Line restriction sends `0` to `0`. -/
@[simp, grind =]
theorem lineRestrict_zero (a b : σ → R) :
    (0 : MvPolynomial σ R).lineRestrict a b = 0 :=
  map_zero _

/-- Line restriction sends `1` to `1`. -/
@[simp, grind =]
theorem lineRestrict_one (a b : σ → R) :
    (1 : MvPolynomial σ R).lineRestrict a b = 1 :=
  map_one _

/-- Line restriction of a scalar polynomial `C r` is `Polynomial.C r`. -/
@[simp, grind =]
theorem lineRestrict_C (a b : σ → R) (r : R) :
    (C r).lineRestrict a b = Polynomial.C r := by
  simp [lineRestrict_def]

/-- Line restriction of a coordinate variable `X i` is
`Polynomial.C (a i) + Polynomial.C (b i) * X`. -/
@[simp, grind =]
theorem lineRestrict_X (a b : σ → R) (i : σ) :
    (X i).lineRestrict a b = Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X := by
  simp [lineRestrict_def]

/-- Line restriction is additive. -/
@[simp]
theorem lineRestrict_add (P Q : MvPolynomial σ R) (a b : σ → R) :
    (P + Q).lineRestrict a b = P.lineRestrict a b + Q.lineRestrict a b :=
  map_add _ _ _

/-- Line restriction is multiplicative. -/
@[simp]
theorem lineRestrict_mul (P Q : MvPolynomial σ R) (a b : σ → R) :
    (P * Q).lineRestrict a b = P.lineRestrict a b * Q.lineRestrict a b :=
  map_mul _ _ _

/-- Line restriction commutes with natural-number powers. -/
@[simp]
theorem lineRestrict_pow (P : MvPolynomial σ R) (a b : σ → R) (k : ℕ) :
    (P ^ k).lineRestrict a b = P.lineRestrict a b ^ k :=
  map_pow _ _ _

/-- Restricting along the zero direction yields `Polynomial.C (eval a P)`. -/
theorem lineRestrict_zero_dir (P : MvPolynomial σ R) (a : σ → R) :
    P.lineRestrict a 0 = Polynomial.C (eval a P) := by
  rw [lineRestrict_def]
  have h0 : (fun i ↦ Polynomial.C (a i) + Polynomial.C ((0 : σ → R) i) * Polynomial.X) =
      fun i ↦ Polynomial.C (a i) :=
    _root_.funext fun i ↦ by simp
  rw [h0]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp_all
  | mul_X p i hp => simp_all

/-- Evaluating `P.lineRestrict a b` at `t` computes `eval (a + t • b) P`. -/
@[simp]
theorem eval_lineRestrict (P : MvPolynomial σ R) (a b : σ → R) (t : R) :
    (P.lineRestrict a b).eval t = eval (a + t • b) P :=
  eval_aeval_C_add_C_mul_X P a b t

/-- The `m`-th coefficient of `P.lineRestrict a b` equals
`eval b (homogeneousComponent m (taylor a P))`. -/
@[simp]
theorem coeff_lineRestrict (P : MvPolynomial σ R) (a b : σ → R) (m : ℕ) :
    (P.lineRestrict a b).coeff m = eval b (homogeneousComponent m (taylor a P)) :=
  coeff_aeval_C_add_C_mul_X P a b m

/-- Restricting a multivariate polynomial to an affine line does not increase its degree. -/
theorem natDegree_lineRestrict_le (P : MvPolynomial σ R) (a b : σ → R) :
    (P.lineRestrict a b).natDegree ≤ P.totalDegree := by
  rw [lineRestrict_def, aeval_def, ← coe_eval₂Hom]
  simpa only [Polynomial.algebraMap_eq, RingHom.comp_id] using
    natDegree_eval₂_C_add_C_mul_X_le P (RingHom.id R) a b

/-- Line restriction commutes with Taylor shifts on the basepoint. -/
theorem lineRestrict_taylor (P : MvPolynomial σ R) (a b v : σ → R) :
    (taylor v P).lineRestrict a b = P.lineRestrict (a + v) b := by
  rw [lineRestrict_def, taylor_apply, lineRestrict_def, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp [Polynomial.algebraMap_eq]
  ring

/-- Composing `P.lineRestrict a b` with `Polynomial.C s + Polynomial.C c * X`
yields `P.lineRestrict (a + s • b) (c • b)`. -/
theorem lineRestrict_comp_C_add_C_mul_X (P : MvPolynomial σ R) (a b : σ → R) (s c : R) :
    (P.lineRestrict a b).comp (Polynomial.C s + Polynomial.C c * Polynomial.X) =
      P.lineRestrict (a + s • b) (c • b) := by
  rw [lineRestrict_def, lineRestrict_def]
  have hcomp :
      (P.aeval fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).comp
          (Polynomial.C s + Polynomial.C c * Polynomial.X) =
        ((Polynomial.aeval (Polynomial.C s + Polynomial.C c * Polynomial.X)).comp
          (aeval fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) P :=
    rfl
  rw [hcomp]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp [Polynomial.algebraMap_eq]
  ring

/-- Taking the univariate Taylor shift `Polynomial.taylor t₀` of `P.lineRestrict a b` shifts the
line basepoint to `a + t₀ • b`. -/
theorem taylor_lineRestrict (P : MvPolynomial σ R) (a b : σ → R) (t₀ : R) :
    Polynomial.taylor t₀ (P.lineRestrict a b) = P.lineRestrict (a + t₀ • b) b := by
  have h : Polynomial.taylor t₀ (P.lineRestrict a b) =
      (P.lineRestrict a b).comp (Polynomial.C t₀ + Polynomial.C 1 * Polynomial.X) := by
    rw [Polynomial.taylor_apply]
    simp [add_comm]
  rw [h, lineRestrict_comp_C_add_C_mul_X, one_smul]

end LineRestrict

section LineRestrictRing

variable {σ R : Type*} [CommRing R]

/-- Line restriction commutes with negation. -/
@[simp]
theorem lineRestrict_neg (P : MvPolynomial σ R) (a b : σ → R) :
    (-P).lineRestrict a b = -P.lineRestrict a b :=
  map_neg _ _

/-- Line restriction commutes with subtraction. -/
@[simp]
theorem lineRestrict_sub (P Q : MvPolynomial σ R) (a b : σ → R) :
    (P - Q).lineRestrict a b = P.lineRestrict a b - Q.lineRestrict a b :=
  map_sub _ _ _

end LineRestrictRing

section LineOrder

variable {σ R : Type*} [CommSemiring R]

/-- The order of vanishing of `P` along the affine line `t ↦ a + t • b` at parameter `t₀ : R`. -/
noncomputable def lineOrder (P : MvPolynomial σ R) (a b : σ → R) (t₀ : R) : ℕ∞ :=
  (P.lineRestrict a b).vanishingOrder t₀

/-- Definitional formula for `MvPolynomial.lineOrder`. -/
theorem lineOrder_def (P : MvPolynomial σ R) (a b : σ → R) (t₀ : R) :
    P.lineOrder a b t₀ = (P.lineRestrict a b).vanishingOrder t₀ :=
  rfl

/-- The zero polynomial has infinite line order along every line at every parameter. -/
@[simp, grind =]
theorem lineOrder_zero (a b : σ → R) (t₀ : R) :
    (0 : MvPolynomial σ R).lineOrder a b t₀ = ⊤ := by
  simp [lineOrder_def]

/-- `P.lineOrder a b t₀ = ⊤` iff `P` vanishes identically along the line
(`P.lineRestrict a b = 0`). -/
theorem lineOrder_eq_top_iff (P : MvPolynomial σ R) (a b : σ → R) (t₀ : R) :
    P.lineOrder a b t₀ = ⊤ ↔ P.lineRestrict a b = 0 := by
  rw [lineOrder_def, Polynomial.vanishingOrder_eq_top_iff]

/-- **Hasse-derivative characterization of line vanishing order**: `(n : ℕ∞) ≤ P.lineOrder a b t₀`
iff all univariate Hasse derivatives `(Polynomial.hasseDeriv k (P.lineRestrict a b)).eval t₀`
with `k < n` vanish. -/
theorem le_lineOrder_iff {P : MvPolynomial σ R} {a b : σ → R} {t₀ : R} {n : ℕ} :
    (n : ℕ∞) ≤ P.lineOrder a b t₀ ↔
      ∀ k < n, (Polynomial.hasseDeriv k (P.lineRestrict a b)).eval t₀ = 0 := by
  rw [lineOrder_def, Polynomial.le_vanishingOrder_iff]

/-- Re-centering the line at `a + t₀ • b` reduces `P.lineOrder a b t₀` to
`P.lineOrder (a + t₀ • b) b 0`. -/
theorem lineOrder_eq_lineOrder_zero (P : MvPolynomial σ R) (a b : σ → R) (t₀ : R) :
    P.lineOrder a b t₀ = P.lineOrder (a + t₀ • b) b 0 := by
  rw [lineOrder_def, lineOrder_def, Polynomial.vanishingOrder_def, Polynomial.vanishingOrder_def,
    taylor_lineRestrict, Polynomial.taylor_zero]

/-- **Ambient-to-line vanishing order inequality**: restricting a multivariate polynomial `P` to an
affine line `t ↦ a + t • b` cannot decrease its vanishing order at `a + t₀ • b`. -/
theorem orderAt_le_lineOrder (P : MvPolynomial σ R) (a b : σ → R) (t₀ : R) :
    P.orderAt (a + t₀ • b) ≤ P.lineOrder a b t₀ := by
  rw [lineOrder_eq_lineOrder_zero, lineOrder_def,
    Polynomial.vanishingOrder_eq_trailingDegree_taylor, Polynomial.taylor_zero, lineRestrict_def]
  exact orderAt_le_trailingDegree_aeval_C_add_C_mul_X P (a + t₀ • b) b

/-- `0 < P.lineOrder a b t₀` iff `eval (a + t₀ • b) P = 0`. -/
theorem lineOrder_pos_iff {P : MvPolynomial σ R} {a b : σ → R} {t₀ : R} :
    0 < P.lineOrder a b t₀ ↔ eval (a + t₀ • b) P = 0 := by
  rw [lineOrder_def, Polynomial.vanishingOrder_pos_iff, eval_lineRestrict]

/-- `P.lineOrder a b t₀ = 0` iff `eval (a + t₀ • b) P ≠ 0`. -/
theorem lineOrder_eq_zero_iff {P : MvPolynomial σ R} {a b : σ → R} {t₀ : R} :
    P.lineOrder a b t₀ = 0 ↔ eval (a + t₀ • b) P ≠ 0 := by
  rw [lineOrder_def, Polynomial.vanishingOrder_eq_zero_iff, eval_lineRestrict]

/-- The line order of a sum is at least the minimum of the line orders of the summands. -/
theorem min_lineOrder_le_lineOrder_add (P Q : MvPolynomial σ R) (a b : σ → R) (t₀ : R) :
    min (P.lineOrder a b t₀) (Q.lineOrder a b t₀) ≤ (P + Q).lineOrder a b t₀ := by
  simpa only [lineOrder_def, lineRestrict_add] using
    Polynomial.min_vanishingOrder_le_vanishingOrder_add
      (P.lineRestrict a b) (Q.lineRestrict a b) t₀

/-- The line order of a product is at least the sum of the line orders of the factors. -/
theorem le_lineOrder_mul (P Q : MvPolynomial σ R) (a b : σ → R) (t₀ : R) :
    P.lineOrder a b t₀ + Q.lineOrder a b t₀ ≤ (P * Q).lineOrder a b t₀ := by
  simpa only [lineOrder_def, lineRestrict_mul] using
    Polynomial.le_vanishingOrder_mul (P.lineRestrict a b) (Q.lineRestrict a b) t₀

/-- Over a zero-divisor-free commutative semiring, `lineOrder` is additive on products. -/
theorem lineOrder_mul [NoZeroDivisors R] (P Q : MvPolynomial σ R) (a b : σ → R) (t₀ : R) :
    (P * Q).lineOrder a b t₀ = P.lineOrder a b t₀ + Q.lineOrder a b t₀ := by
  simpa only [lineOrder_def, lineRestrict_mul] using
    Polynomial.vanishingOrder_mul (P.lineRestrict a b) (Q.lineRestrict a b) t₀

/-- Line vanishing order commutes with Taylor shifts on the basepoint. -/
@[simp]
theorem lineOrder_taylor (P : MvPolynomial σ R) (a b v : σ → R) (t₀ : R) :
    (taylor v P).lineOrder a b t₀ = P.lineOrder (a + v) b t₀ := by
  rw [lineOrder_def, lineRestrict_taylor, lineOrder_def]

/-- **Parametrization invariance of line order**: over any field `K` (including `ZMod 2`), two
affine-line parametrizations with the same image and the same marked point determine the same line
vanishing order, both in the degenerate case `b = 0` and in the nondegenerate case `b ≠ 0`. -/
theorem lineOrder_eq_of_lineRange_eq {K : Type*} [Field K] (P : MvPolynomial σ K)
    {a b a' b' : σ → K} {t₀ t₀' : K}
    (hrange : Set.range (fun t : K ↦ a + t • b) = Set.range (fun t : K ↦ a' + t • b'))
    (hpt : a + t₀ • b = a' + t₀' • b') :
    P.lineOrder a b t₀ = P.lineOrder a' b' t₀' := by
  by_cases hb : b = 0
  · subst hb
    have ha' : a' ∈ Set.range (fun t : K ↦ a + t • (0 : σ → K)) := by
      rw [hrange]
      exact ⟨0, by simp⟩
    obtain ⟨_, ht₁⟩ := ha'
    have ha_eq : a' = a := by simpa using ht₁.symm
    have hab' : a' + (1 : K) • b' ∈ Set.range (fun t : K ↦ a + t • (0 : σ → K)) := by
      rw [hrange]
      exact ⟨1, rfl⟩
    obtain ⟨_, ht₂⟩ := hab'
    have hb' : b' = 0 := by
      have h' : a' + b' = a := by simpa using ht₂.symm
      rw [ha_eq] at h'
      exact add_eq_left.mp h'
    subst ha_eq hb'
    rw [lineOrder_def, lineOrder_def, lineRestrict_zero_dir]
    exact Polynomial.vanishingOrder_C_eq_vanishingOrder_C (eval a' P) t₀ t₀'
  · have ha_mem : a ∈ Set.range (fun t : K ↦ a' + t • b') := by
      rw [← hrange]
      exact ⟨0, by simp⟩
    have hab_mem : a + b ∈ Set.range (fun t : K ↦ a' + t • b') := by
      rw [← hrange]
      exact ⟨1, by simp⟩
    obtain ⟨u, hu⟩ := ha_mem
    obtain ⟨v, hv⟩ := hab_mem
    dsimp only at hu hv
    have hvu : (v - u) • b' = b := by
      calc (v - u) • b' = (a' + v • b') - (a' + u • b') := by
            rw [sub_smul]; abel
        _ = (a + b) - a := by rw [hv, hu]
        _ = b := add_sub_cancel_left a b
    have hvu_ne : v - u ≠ 0 := by
      intro h0
      apply hb
      rw [← hvu, h0, zero_smul]
    set c : K := (v - u)⁻¹
    have hc_ne : c ≠ 0 := inv_ne_zero hvu_ne
    have hb' : b' = c • b := by
      rw [← hvu, smul_smul, inv_mul_cancel₀ hvu_ne, one_smul]
    set s₀ : K := t₀ - c * t₀'
    have ha' : a' = a + s₀ • b := by
      have h1 : a' = (a + t₀ • b) - t₀' • b' := eq_sub_of_add_eq hpt.symm
      rw [h1, hb', smul_smul, mul_comm t₀' c]
      dsimp only [s₀]
      rw [sub_smul]
      abel
    have hs_eq : s₀ + c * t₀' = t₀ := sub_add_cancel t₀ (c * t₀')
    rw [lineOrder_def, lineOrder_def, ha', hb', ← lineRestrict_comp_C_add_C_mul_X,
      Polynomial.vanishingOrder_comp_C_add_C_mul_X (P.lineRestrict a b) s₀ hc_ne t₀', hs_eq]

end LineOrder

section MultiplicitySchwartzZippel

variable {σ R : Type*} [CommRing R] [IsDomain R]

private lemma sum_toNat_orderAt_piFinset_le :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) R} (_ : P ≠ 0) (S : Finset R),
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ S), (P.orderAt p).toNat ≤
        P.totalDegree * S.card ^ (n - 1)
  | 0, P, hP, S => by
    set c : R := P.coeff 0
    have hPc : P = C c := P.eq_C_of_isEmpty
    have hc : c ≠ 0 := fun h0 ↦ hP (by rw [hPc, h0, map_zero])
    have hzero : ∀ p : Fin 0 → R, (P.orderAt p).toNat = 0 := fun p ↦ by
      rw [hPc, orderAt_C_of_ne_zero hc, ENat.toNat_zero]
    simp_rw [hzero, Finset.sum_const_zero]
    exact Nat.zero_le _
  | m + 1, P, hP, S => by
    classical
    set Q : Polynomial (MvPolynomial (Fin m) R) := finSuccEquiv R m P
    have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hP
    set d : ℕ := Q.natDegree
    set A : MvPolynomial (Fin m) R := Q.leadingCoeff
    have hA : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hdeg_add : A.totalDegree + d ≤ P.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le P d hA
    have hsplit :
        ∑ p ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ S), (P.orderAt p).toNat =
          ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ S),
            ∑ x₀ ∈ S, (P.orderAt (Fin.cons x₀ y)).toNat := by
      have hset :
          Fintype.piFinset (fun _ : Fin (m + 1) ↦ S) =
            (S ×ˢ Fintype.piFinset (fun _ : Fin m ↦ S)).map
              (Fin.consEquiv (fun _ : Fin (m + 1) ↦ R)).toEmbedding := by
        simpa [Fin.tail_def] using
          Finset.filter_piFinset_eq_map_consEquiv (fun _ : Fin (m + 1) ↦ S) (fun _ ↦ True)
      rw [hset, Finset.sum_map, Finset.sum_product_right]
      rfl
    have hfiber (y : Fin m → R) :
        ∑ x₀ ∈ S, (P.orderAt (Fin.cons x₀ y)).toNat ≤
          S.card * (A.orderAt y).toNat + d := by
      set l : ℕ := (A.orderAt y).toNat
      have hl_eq : A.orderAt y = (l : ℕ∞) :=
        (ENat.natCast_toNat (orderAt_eq_top_iff.not.2 hA)).symm
      obtain ⟨⟨β, hβeval, hβdeg⟩, _⟩ := orderAt_eq_coe_iff_hasseDeriv.mp hl_eq
      set P_y : MvPolynomial (Fin (m + 1)) R := hasseDeriv (Finsupp.cons 0 β) P
      set g_y : Polynomial R := (finSuccEquiv R m P_y).map (eval y)
      have hg_coeff (i : ℕ) : g_y.coeff i = eval y (hasseDeriv β (Q.coeff i)) := by
        dsimp only [g_y]
        rw [Polynomial.coeff_map, coeff_finSuccEquiv_hasseDeriv_cons 0 β P i,
          Polynomial.hasseDeriv_zero, LinearMap.id_apply]
      have hg_ne : g_y ≠ 0 := by
        intro hg0
        have h0 : g_y.coeff d = 0 := by rw [hg0, Polynomial.coeff_zero]
        rw [hg_coeff d] at h0
        exact hβeval h0
      have hg_deg : g_y.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
        rw [hg_coeff i, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, map_zero]
      have hx₀_le (x₀ : R) :
          (P.orderAt (Fin.cons x₀ y)).toNat ≤ l + g_y.rootMultiplicity x₀ := by
        set r : ℕ := (P.orderAt (Fin.cons x₀ y)).toNat
        have hr_eq : P.orderAt (Fin.cons x₀ y) = (r : ℕ∞) :=
          (ENat.natCast_toNat (orderAt_eq_top_iff.not.2 hP)).symm
        have hPy_le : ((r - l : ℕ) : ℕ∞) ≤ P_y.orderAt (Fin.cons x₀ y) := by
          have hdeg_cons : (Finsupp.cons (0 : ℕ) β).degree = l := by
            rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, zero_add]
            simpa [Finsupp.degree_eq_sum] using hβdeg
          rw [← hdeg_cons]
          exact le_orderAt_hasseDeriv_of_le (le_of_eq hr_eq.symm) (Finsupp.cons 0 β)
        have hrm : r - l ≤ g_y.rootMultiplicity x₀ := by
          rw [Polynomial.le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hg_ne]
          intro k hk
          have h1 : Polynomial.hasseDeriv k g_y =
              (finSuccEquiv R m (hasseDeriv (Finsupp.single 0 k) P_y)).map (eval y) := by
            dsimp only [g_y]
            rw [Polynomial.hasseDeriv_map, ← finSuccEquiv_hasseDeriv_single_zero]
          have h2 :
              ((finSuccEquiv R m (hasseDeriv (Finsupp.single 0 k) P_y)).map (eval y)).eval x₀ =
                eval (Fin.cons x₀ y) (hasseDeriv (Finsupp.single 0 k) P_y) := by
            simp only [eval_eq_eval_mv_eval']
          rw [h1, h2]
          exact le_orderAt_iff_forall_hasseDeriv.mp hPy_le (Finsupp.single 0 k) (by simpa using hk)
        omega
      calc ∑ x₀ ∈ S, (P.orderAt (Fin.cons x₀ y)).toNat
          ≤ ∑ x₀ ∈ S, (l + g_y.rootMultiplicity x₀) :=
            Finset.sum_le_sum fun x₀ _ ↦ hx₀_le x₀
        _ = S.card * l + ∑ x₀ ∈ S, g_y.rootMultiplicity x₀ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ ≤ S.card * l + g_y.natDegree :=
            Nat.add_le_add_left (Polynomial.sum_rootMultiplicity_le_natDegree g_y S) _
        _ ≤ S.card * l + d := Nat.add_le_add_left hg_deg _
    have h_ind := sum_toNat_orderAt_piFinset_le hA S
    have hcard_pi : (Fintype.piFinset (fun _ : Fin m ↦ S)).card = S.card ^ m := by
      simp [Fintype.card_piFinset]
    have hmul_pow : S.card * (A.totalDegree * S.card ^ (m - 1)) = A.totalDegree * S.card ^ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hA0 : A.totalDegree = 0 := by
          rw [A.eq_C_of_isEmpty, totalDegree_C]
        simp [hA0]
      · calc S.card * (A.totalDegree * S.card ^ (m - 1))
            = A.totalDegree * (S.card ^ (m - 1) * S.card) := by ring
          _ = A.totalDegree * S.card ^ m := by
            rw [← pow_succ, Nat.sub_add_cancel hm]
    calc ∑ p ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ S), (P.orderAt p).toNat
        = ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ S),
            ∑ x₀ ∈ S, (P.orderAt (Fin.cons x₀ y)).toNat := hsplit
      _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ S),
            (S.card * (A.orderAt y).toNat + d) := Finset.sum_le_sum fun y _ ↦ hfiber y
      _ = S.card * (∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ S), (A.orderAt y).toNat) +
            S.card ^ m * d := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_pi, smul_eq_mul]
      _ ≤ S.card * (A.totalDegree * S.card ^ (m - 1)) + S.card ^ m * d :=
          Nat.add_le_add_right (Nat.mul_le_mul_left S.card h_ind) _
      _ = (A.totalDegree + d) * S.card ^ m := by
          rw [hmul_pow]
          ring
      _ ≤ P.totalDegree * S.card ^ ((m + 1) - 1) := by
          simpa using Nat.mul_le_mul_right (S.card ^ m) hdeg_add

/-- **Multiplicity Schwartz–Zippel lemma (coordinate `Fin n` version)**
(Dvir–Kopparty–Saraf–Sudan): over any integral domain `R`, for any nonzero polynomial
`P : MvPolynomial (Fin n) R` and finite subset `S : Finset R`, the sum of vanishing orders of `P`
over the grid `S ^ n` is at most `(P.totalDegree * S.card ^ (n - 1) : ℕ∞)`. -/
theorem sum_orderAt_piFinset_le {n : ℕ} {P : MvPolynomial (Fin n) R} (hP : P ≠ 0)
    (S : Finset R) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ S), P.orderAt p ≤
      (P.totalDegree * S.card ^ (n - 1) : ℕ∞) := by
  have hcast :
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ S), P.orderAt p =
        ((∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ S), (P.orderAt p).toNat : ℕ) : ℕ∞) := by
    push_cast
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (ENat.natCast_toNat (orderAt_eq_top_iff.not.2 hP)).symm
  rw [hcast]
  exact_mod_cast sum_toNat_orderAt_piFinset_le hP S

/-- **Multiplicity Schwartz–Zippel lemma (arbitrary finite variable index `σ`)**
(Dvir–Kopparty–Saraf–Sudan): over any integral domain `R` and any finite variable index type `σ`,
for any nonzero polynomial `P : MvPolynomial σ R` and finite subset `S : Finset R`,
`∑ p ∈ Fintype.piFinset (fun _ : σ ↦ S), P.orderAt p ≤`
`(P.totalDegree * S.card ^ (Fintype.card σ - 1) : ℕ∞)`. -/
theorem sum_orderAt_le [Fintype σ] [DecidableEq σ] {P : MvPolynomial σ R} (hP : P ≠ 0)
    (S : Finset R) :
    ∑ p ∈ Fintype.piFinset (fun _ : σ ↦ S), P.orderAt p ≤
      (P.totalDegree * S.card ^ (Fintype.card σ - 1) : ℕ∞) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin σ
  let Q : MvPolynomial (Fin (Fintype.card σ)) R := rename e P
  have hQ : Q ≠ 0 := fun h0 ↦
    hP (rename_injective _ e.injective (h0.trans (map_zero _).symm))
  have hdeg : Q.totalDegree = P.totalDegree := totalDegree_renameEquiv e P
  let eqv : (σ → R) ≃ (Fin (Fintype.card σ) → R) :=
    { toFun := fun p ↦ p ∘ e.symm
      invFun := fun q ↦ q ∘ e
      left_inv := fun p ↦ _root_.funext fun i ↦ by dsimp; simp
      right_inv := fun q ↦ _root_.funext fun j ↦ by dsimp; simp }
  have hsum :
      ∑ p ∈ Fintype.piFinset (fun _ : σ ↦ S), P.orderAt p =
        ∑ q ∈ Fintype.piFinset (fun _ : Fin (Fintype.card σ) ↦ S), Q.orderAt q := by
    refine Finset.sum_equiv eqv (fun p ↦ ?_) (fun p _ ↦ ?_)
    · simp only [Fintype.mem_piFinset, eqv]
      exact ⟨fun h j ↦ h (e.symm j), fun h i ↦ by simpa using h (e i)⟩
    · have hord := orderAt_rename (R := R) e.injective P (eqv p)
      have hcomp : eqv p ∘ e = p := _root_.funext fun i ↦ by simp [eqv]
      rw [hcomp] at hord
      exact hord.symm
  rw [hsum, ← hdeg]
  exact sum_orderAt_piFinset_le hQ S

/-- **Natural-number multiplicity Schwartz–Zippel bound**: if `m : (σ → R) → ℕ` satisfies
`(m p : ℕ∞) ≤ P.orderAt p` for every `p` in the product grid `S ^ σ`, then
`∑ p ∈ Fintype.piFinset (fun _ : σ ↦ S), m p ≤ P.totalDegree * S.card ^ (Fintype.card σ - 1)`. -/
theorem sum_le_totalDegree_mul_card_pow_of_le_orderAt [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (S : Finset R) (m : (σ → R) → ℕ)
    (hm : ∀ p ∈ Fintype.piFinset (fun _ : σ ↦ S), (m p : ℕ∞) ≤ P.orderAt p) :
    ∑ p ∈ Fintype.piFinset (fun _ : σ ↦ S), m p ≤
      P.totalDegree * S.card ^ (Fintype.card σ - 1) := by
  have hcast :
      ((∑ p ∈ Fintype.piFinset (fun _ : σ ↦ S), m p : ℕ) : ℕ∞) ≤
        (P.totalDegree * S.card ^ (Fintype.card σ - 1) : ℕ∞) := by
    push_cast
    exact (Finset.sum_le_sum hm).trans (sum_orderAt_le hP S)
  exact_mod_cast hcast

/-- **Uniform-multiplicity Schwartz–Zippel bound**: if a nonzero polynomial `P : MvPolynomial σ R`
vanishes to order at least `r` at every point of a subset `T` of the grid `S ^ σ`, then
`T.card * r ≤ P.totalDegree * S.card ^ (Fintype.card σ - 1)`. -/
theorem card_mul_le_totalDegree_mul_card_pow_of_le_orderAt [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (S : Finset R) {T : Finset (σ → R)}
    (hTS : T ⊆ Fintype.piFinset (fun _ : σ ↦ S)) {r : ℕ}
    (hr : ∀ p ∈ T, (r : ℕ∞) ≤ P.orderAt p) :
    T.card * r ≤ P.totalDegree * S.card ^ (Fintype.card σ - 1) := by
  classical
  let m : (σ → R) → ℕ := fun p ↦ if p ∈ T then r else 0
  have hm : ∀ p ∈ Fintype.piFinset (fun _ : σ ↦ S), (m p : ℕ∞) ≤ P.orderAt p := by
    intro p _
    by_cases hp : p ∈ T
    · simpa [m, hp] using hr p hp
    · simp [m, hp]
  have hsum := sum_le_totalDegree_mul_card_pow_of_le_orderAt hP S m hm
  have heq : ∑ p ∈ Fintype.piFinset (fun _ : σ ↦ S), m p = T.card * r := by
    rw [← Finset.sum_filter]
    have hfilt : (Fintype.piFinset (fun _ : σ ↦ S)).filter (· ∈ T) = T := by
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hp ↦ hTS hp
    rw [hfilt, Finset.sum_const, smul_eq_mul]
  rwa [heq] at hsum

end MultiplicitySchwartzZippel

section Witnesses

private lemma X_zero_sub_X_one_sq_ne_zero_zmod_three :
    ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := by
  intro h0
  have hev := congrArg (eval ![1, 0]) h0
  simp at hev

/-- The polynomial `(X 0 - X 1) ^ 2` over `ZMod 3` has `totalDegree = 2`, order `2` on the
diagonal `p 0 = p 1`, order `0` off the diagonal, and achieves exact equality
`∑ p ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Finset.univ), orderAt p = 2 * 3 ^ (2 - 1)` in
`sum_orderAt_piFinset_le`. -/
theorem sum_orderAt_X_zero_sub_X_one_sq_zmod_three :
    ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 ∧
    ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree = 2 ∧
    (∀ p : Fin 2 → ZMod 3,
      ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)).orderAt p =
        if p 0 = p 1 then 2 else 0) ∧
    ∑ p ∈ Fintype.piFinset (fun _ : Fin 2 ↦ (Finset.univ : Finset (ZMod 3))),
      ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)).orderAt p =
        (2 * 3 ^ (2 - 1) : ℕ∞) := by
  refine ⟨X_zero_sub_X_one_sq_ne_zero_zmod_three, ?_, ?_, ?_⟩
  · have hle : ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 2 := by
      refine (totalDegree_pow _ 2).trans ?_
      have hlin : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans
          (max_le (totalDegree_X (0 : Fin 2) (R := ZMod 3)).le
            (totalDegree_X (1 : Fin 2) (R := ZMod 3)).le)
      omega
    have hge : 2 ≤ ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree := by
      have hc :
          (((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)).coeff (Finsupp.single 0 2)) ≠ 0 := by
        rw [sub_sq, X_pow_eq_monomial, X_pow_eq_monomial,
          ← lcoeff_apply (R := ZMod 3), map_add, map_sub, lcoeff_apply, lcoeff_apply, lcoeff_apply]
        have h1 :
            (2 * X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3)).coeff (Finsupp.single 0 2) = 0 := by
          rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul, X, X, monomial_mul_monomial, coeff_monomial,
            ite_eq_right]
          · simp
          · intro h
            have h1 := DFunLike.congr_fun h 1
            simp at h1
        have h2 : (monomial (Finsupp.single (1 : Fin 2) 2) (1 : ZMod 3)).coeff
            (Finsupp.single 0 2) = 0 := by
          rw [coeff_monomial, ite_eq_right]
          intro h
          have h1 := DFunLike.congr_fun h 1
          simp at h1
        simp [h1, h2]
      simpa using le_totalDegree (mem_support_iff.mpr hc)
    omega
  · intro p
    have hlin : ∀ q : Fin 2 → ZMod 3,
        (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)).orderAt q =
          if q 0 = q 1 then 1 else 0 := by
      intro q
      split_ifs with hq
      · have h0 : eval q (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) = 0 := by simp [hq]
        have h1 : eval q (pderiv 0 (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3))) ≠ 0 := by
          simp
        exact orderAt_eq_one_of_eval_pderiv_ne_zero h0 h1
      · exact orderAt_eq_zero_iff.mpr (by simpa [sub_eq_zero] using hq)
    rw [orderAt_pow, hlin p]
    split_ifs <;> simp
  · have hpi :
        Fintype.piFinset (fun _ : Fin 2 ↦ (Finset.univ : Finset (ZMod 3))) = Finset.univ := by
      ext p; simp
    rw [hpi]
    have hord : ∀ p : Fin 2 → ZMod 3,
        ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 3)).orderAt p =
          if p 0 = p 1 then 2 else 0 := by
      intro p
      by_cases hq : p 0 = p 1
      · have h0 : eval p (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) = 0 := by simp [hq]
        have h1 : eval p (pderiv 0 (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3))) ≠ 0 := by
          simp
        rw [orderAt_pow, orderAt_eq_one_of_eval_pderiv_ne_zero h0 h1]
        simp [hq]
      · rw [orderAt_pow, orderAt_eq_zero_iff.mpr (by simpa [sub_eq_zero] using hq)]
        simp [hq]
    simp_rw [hord]
    decide

/-- **Characteristic-`2` separation and sharpness witness**: over `ZMod 2`, `X 0 ^ 2` is annihilated
by `pderiv 0`, yet `orderAt` detects its exact vanishing order `2` at `0` (and `0` at `1`),
achieving exact equality `2 = 2 * 2 ^ (1 - 1)` in `sum_orderAt_piFinset_le`. -/
theorem char_two_orderAt_vs_pderiv_X_sq :
    pderiv 0 (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 ∧
    (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).orderAt 0 = 2 ∧
    (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).orderAt (fun _ ↦ 1) = 0 ∧
    ∑ p ∈ Fintype.piFinset (fun _ : Fin 1 ↦ (Finset.univ : Finset (ZMod 2))),
      (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).orderAt p = (2 * 2 ^ (1 - 1) : ℕ∞) := by
  refine ⟨iterate_pderiv_X_sq_zmod_two le_rfl, orderAt_zero_X_sq_zmod_two, ?_, ?_⟩
  · exact orderAt_eq_zero_iff.mpr (by simp)
  · have hpi :
        Fintype.piFinset (fun _ : Fin 1 ↦ (Finset.univ : Finset (ZMod 2))) = Finset.univ := by
      ext p; simp
    rw [hpi]
    have h01 : ∀ p : Fin 1 → ZMod 2,
        (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).orderAt p = if p 0 = 0 then 2 else 0 := by
      intro p
      by_cases hp : p 0 = 0
      · have hpz : p = 0 := _root_.funext fun i ↦ by rw [Fin.eq_zero i, hp]; rfl
        subst hpz
        simp [orderAt_zero_X_sq_zmod_two]
      · have hne : eval p (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 := by
          simpa using hp
        rw [orderAt_eq_zero_iff.mpr hne, ite_eq_right hp]
    simp_rw [h01]
    decide

/-- **Characteristic-`2` line-order witness**: for `P = X 0 * X 1` over `ZMod 2`, `P.orderAt 0 = 2`;
along the coordinate axis `![1, 0]` the line restriction vanishes identically (`lineOrder = ⊤`),
while along the diagonal `![1, 1]` it achieves equality `lineOrder = 2 = orderAt 0`, unchanged
under reparametrizing the two-point line `{![0, 0], ![1, 1]}`. -/
theorem lineOrder_X_zero_mul_X_one_zmod_two :
    (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).orderAt 0 = 2 ∧
    (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).lineOrder 0 ![1, 0] 0 = ⊤ ∧
    (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).lineOrder 0 ![1, 1] 0 = 2 ∧
    (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).lineOrder ![1, 1] ![1, 1] 1 = 2 := by
  have hord : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).orderAt 0 = 2 := by
    rw [orderAt_mul]
    have h0 : (X 0 : MvPolynomial (Fin 2) (ZMod 2)).orderAt 0 = 1 := by
      simpa using orderAt_X_sub_C (0 : Fin 2 → ZMod 2) 0
    have h1 : (X 1 : MvPolynomial (Fin 2) (ZMod 2)).orderAt 0 = 1 := by
      simpa using orderAt_X_sub_C (0 : Fin 2 → ZMod 2) 1
    rw [h0, h1]
    norm_num
  have htop : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).lineOrder 0 ![1, 0] 0 = ⊤ := by
    rw [lineOrder_eq_top_iff]
    simp
  have hdiag : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).lineOrder 0 ![1, 1] 0 = 2 := by
    rw [lineOrder_def, lineRestrict_mul, Polynomial.vanishingOrder_mul]
    have hx :
        ((X 0 : MvPolynomial (Fin 2) (ZMod 2)).lineRestrict 0 ![1, 1]).vanishingOrder 0 =
          1 := by
      simpa using Polynomial.vanishingOrder_X_sub_C (0 : ZMod 2)
    have hy :
        ((X 1 : MvPolynomial (Fin 2) (ZMod 2)).lineRestrict 0 ![1, 1]).vanishingOrder 0 =
          1 := by
      simpa using Polynomial.vanishingOrder_X_sub_C (0 : ZMod 2)
    rw [hx, hy]
    norm_num
  have hreparam :
      (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).lineOrder ![1, 1] ![1, 1] 1 = 2 := by
    rw [← hdiag]
    symm
    refine lineOrder_eq_of_lineRange_eq (X 0 * X 1) ?_ ?_
    · ext p
      simp only [Set.mem_range]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t + 1, _root_.funext fun i ↦ ?_⟩
        fin_cases i <;> dsimp <;> fin_cases t <;> decide
      · rintro ⟨t, rfl⟩
        refine ⟨t + 1, _root_.funext fun i ↦ ?_⟩
        fin_cases i <;> dsimp <;> fin_cases t <;> decide
    · ext i
      fin_cases i <;> decide
  exact ⟨hord, htop, hdiag, hreparam⟩

end Witnesses

end MvPolynomial
